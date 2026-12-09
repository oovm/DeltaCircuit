/-
# 通信矩阵的秩瓶颈

每条通信记录（叶子）的输入对集合是一个矩形：若 `(x₁, y₁)` 与 `(x₂, y₂)`
到达同一叶子，则交叉组合也到达该叶子。于是目标矩阵可以分解成
“叶子数”个矩形示性矩阵之和。

矩形示性矩阵是列向量与行向量的外积，秩不超过一；矩阵秩对加法次可加，
所以目标矩阵的秩不超过叶子数，再由叶子数不超过 `2^深度` 得到秩瓶颈。

推论：equality 矩阵是单位矩阵，秩为 `2^n`，因此任何确定性两方协议
至少需要 `n` 比特通信。这是与愚弄集不同的第二条撞车路线。
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import DeltaCircuitCommunicationComplexity.FoolingSet

namespace DeltaCircuit.CommunicationComplexity

open Protocol

/-- 矩阵秩对加法次可加。 -/
theorem Matrix.rank_add_le {m n : Type*} [Fintype n] [Finite m]
    (left right : Matrix m n ℚ) :
    (left + right).rank ≤ left.rank + right.rank := by
  rw [Matrix.rank_eq_finrank_span_row (left + right),
    Matrix.rank_eq_finrank_span_row left, Matrix.rank_eq_finrank_span_row right]
  have subset : Submodule.span ℚ (Set.range (left + right).row) ≤
      Submodule.span ℚ (Set.range left.row) ⊔ Submodule.span ℚ (Set.range right.row) := by
    rw [Submodule.span_le]
    rintro _ ⟨index, rfl⟩
    have rowEquality : (left + right).row index = left.row index + right.row index := by
      ext column
      simp [Matrix.row, Matrix.add_apply]
    rw [rowEquality]
    exact Submodule.add_mem_sup
      (Submodule.subset_span ⟨index, rfl⟩)
      (Submodule.subset_span ⟨index, rfl⟩)
  exact le_trans (Submodule.finrank_mono subset)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- 矩阵秩对有限和次可加。 -/
theorem Matrix.rank_sum_le {m n ι : Type*} [Fintype n] [Finite m] [DecidableEq ι]
    (indices : Finset ι) (matrices : ι → Matrix m n ℚ) :
    (∑ index ∈ indices, matrices index).rank ≤
      ∑ index ∈ indices, (matrices index).rank := by
  induction indices using Finset.induction with
  | empty => simp [Matrix.rank_zero]
  | insert element rest notMember inductionHypothesis =>
      rw [Finset.sum_insert notMember, Finset.sum_insert notMember]
      exact le_trans (Matrix.rank_add_le _ _)
        (Nat.add_le_add_left inductionHypothesis _)

/-- 到达某叶子的全部输入对的行投影。 -/
noncomputable def leafRows {inputCount : Nat} (protocol : Protocol inputCount)
    (leaf : Leaf) : Finset (Fin inputCount → Bool) := by
  classical
  exact Finset.univ.filter fun aliceInput =>
    ∃ bobInput, protocol.runLeaf aliceInput bobInput = leaf

/-- 到达某叶子的全部输入对的列投影。 -/
noncomputable def leafColumns {inputCount : Nat} (protocol : Protocol inputCount)
    (leaf : Leaf) : Finset (Fin inputCount → Bool) := by
  classical
  exact Finset.univ.filter fun bobInput =>
    ∃ aliceInput, protocol.runLeaf aliceInput bobInput = leaf

/-- 到达同一叶子的输入对恰是行列投影的笛卡尔积。 -/
theorem runLeaf_eq_iff_mem {inputCount : Nat} (protocol : Protocol inputCount)
    (leaf : Leaf) (aliceInput bobInput : Fin inputCount → Bool) :
    protocol.runLeaf aliceInput bobInput = leaf ↔
      aliceInput ∈ leafRows protocol leaf ∧ bobInput ∈ leafColumns protocol leaf := by
  constructor
  · intro same
    constructor
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨bobInput, same⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨aliceInput, same⟩⟩
  · rintro ⟨rowMember, columnMember⟩
    obtain ⟨otherBob, otherBobEquality⟩ := (Finset.mem_filter.mp rowMember).2
    obtain ⟨otherAlice, otherAliceEquality⟩ := (Finset.mem_filter.mp columnMember).2
    have sameLeaves : protocol.runLeaf aliceInput otherBob =
        protocol.runLeaf otherAlice bobInput := by
      rw [otherBobEquality, otherAliceEquality]
    have cross := protocol.runLeaf_cross_eq sameLeaves
    rw [cross.1, otherBobEquality]

/-- 矩形示性矩阵：行集合与列集合的笛卡尔积。 -/
def rectangleMatrix {inputCount : Nat}
    (rows columns : Finset (Fin inputCount → Bool)) :
    Matrix (Fin inputCount → Bool) (Fin inputCount → Bool) ℚ :=
  Matrix.vecMulVec (fun aliceInput => if aliceInput ∈ rows then 1 else 0)
    (fun bobInput => if bobInput ∈ columns then 1 else 0)

/-- 叶子对应的矩形矩阵；叶子输出为假时取零矩阵。 -/
noncomputable def leafMatrix {inputCount : Nat} (protocol : Protocol inputCount)
    (leaf : Leaf) : Matrix (Fin inputCount → Bool) (Fin inputCount → Bool) ℚ :=
  if leaf.2 then rectangleMatrix (leafRows protocol leaf) (leafColumns protocol leaf) else 0

/-- 目标函数的通信矩阵。 -/
def targetMatrix {inputCount : Nat}
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool) :
    Matrix (Fin inputCount → Bool) (Fin inputCount → Bool) ℚ :=
  fun aliceInput bobInput => if target aliceInput bobInput then 1 else 0

/-- 目标矩阵等于全部叶子矩阵之和。 -/
theorem targetMatrix_eq_sum_leaves {inputCount : Nat} (protocol : Protocol inputCount)
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool)
    (correct : protocol.Correct target) :
    targetMatrix target =
      ∑ leaf ∈ protocol.leaves, leafMatrix protocol leaf := by
  ext aliceInput bobInput
  simp only [targetMatrix, Matrix.sum_apply]
  let reachedLeaf : Leaf := protocol.runLeaf aliceInput bobInput
  have reachedLeaf_def : reachedLeaf = protocol.runLeaf aliceInput bobInput := rfl
  have reachedMember : reachedLeaf ∈ protocol.leaves :=
    protocol.runLeaf_mem_leaves aliceInput bobInput
  have onlyReached : ∀ leaf ∈ protocol.leaves, leaf ≠ reachedLeaf →
      leafMatrix protocol leaf aliceInput bobInput = 0 := by
    intro leaf _ different
    have notBoth : ¬ (aliceInput ∈ leafRows protocol leaf ∧
        bobInput ∈ leafColumns protocol leaf) := by
      intro both
      have same : protocol.runLeaf aliceInput bobInput = leaf :=
        (runLeaf_eq_iff_mem protocol leaf aliceInput bobInput).mpr both
      exact different (same.symm.trans reachedLeaf_def.symm)
    simp only [leafMatrix]
    by_cases outputChoice : leaf.2
    · rw [ite_eq_left outputChoice]
      simp only [rectangleMatrix, Matrix.vecMulVec_apply]
      by_cases rowMember : aliceInput ∈ leafRows protocol leaf
      · have columnNot : bobInput ∉ leafColumns protocol leaf := fun columnMember =>
          notBoth ⟨rowMember, columnMember⟩
        simp [rowMember, columnNot]
      · simp [rowMember]
    · rw [ite_eq_right outputChoice]
      simp
  rw [Finset.sum_eq_single reachedLeaf onlyReached]
  · have outputEquality : reachedLeaf.2 = target aliceInput bobInput := by
      have correctness := correct aliceInput bobInput
      simpa [Protocol.run, reachedLeaf_def] using correctness
    have rowMember : aliceInput ∈ leafRows protocol reachedLeaf :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨bobInput, rfl⟩⟩
    have columnMember : bobInput ∈ leafColumns protocol reachedLeaf :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨aliceInput, rfl⟩⟩
    simp only [leafMatrix]
    by_cases outputChoice : reachedLeaf.2
    · rw [ite_eq_left outputChoice]
      have targetTrue : target aliceInput bobInput = true := by
        rw [← outputEquality, outputChoice]
      simp [rectangleMatrix, Matrix.vecMulVec_apply, rowMember, columnMember, targetTrue]
    · rw [ite_eq_right outputChoice]
      have outputFalse : reachedLeaf.2 = false := by
        cases outputValue : reachedLeaf.2 <;> simp_all
      have targetFalse : target aliceInput bobInput = false := by
        rw [← outputEquality, outputFalse]
      simp [targetFalse]
  · intro absent
    exact absurd reachedMember absent

/-- 每个叶子矩阵的秩不超过一。 -/
theorem leafMatrix_rank_le_one {inputCount : Nat} (protocol : Protocol inputCount)
    (leaf : Leaf) : (leafMatrix protocol leaf).rank ≤ 1 := by
  unfold leafMatrix
  by_cases outputChoice : leaf.2
  · rw [ite_eq_left outputChoice]
    exact Matrix.rank_vecMulVec_le _ _
  · rw [ite_eq_right outputChoice, Matrix.rank_zero]
    omega

/-- 秩瓶颈：目标矩阵的秩不超过叶子数。 -/
theorem targetMatrix_rank_le_leaves_card {inputCount : Nat} (protocol : Protocol inputCount)
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool)
    (correct : protocol.Correct target) :
    (targetMatrix target).rank ≤ protocol.leaves.card := by
  rw [targetMatrix_eq_sum_leaves protocol target correct]
  calc (∑ leaf ∈ protocol.leaves, leafMatrix protocol leaf).rank
      ≤ ∑ leaf ∈ protocol.leaves, (leafMatrix protocol leaf).rank :=
        Matrix.rank_sum_le _ _
    _ ≤ ∑ _leaf ∈ protocol.leaves, 1 := by
        apply Finset.sum_le_sum
        intro leaf _
        exact leafMatrix_rank_le_one protocol leaf
    _ = protocol.leaves.card := by simp

/-- 秩瓶颈的深度形式：秩不超过 `2^深度`。 -/
theorem targetMatrix_rank_le_pow_depth {inputCount : Nat} (protocol : Protocol inputCount)
    (target : (Fin inputCount → Bool) → (Fin inputCount → Bool) → Bool)
    (correct : protocol.Correct target) :
    (targetMatrix target).rank ≤ 2 ^ protocol.depth :=
  (targetMatrix_rank_le_leaves_card protocol target correct).trans
    (le_trans protocol.leaves_card_le_leafCount protocol.leafCount_le_pow_depth)

/-- equality 的目标矩阵是单位矩阵。 -/
theorem targetMatrix_equalityTarget_eq_one (inputCount : Nat) :
    targetMatrix (equalityTarget (inputCount := inputCount)) = 1 := by
  ext aliceInput bobInput
  simp [targetMatrix, equalityTarget, Matrix.one_apply]

/-- 由秩瓶颈得到 equality 的 `n` 比特下界。 -/
theorem equality_depth_lower_bound_via_rank {inputCount : Nat} (protocol : Protocol inputCount)
    (correct : protocol.Correct (equalityTarget (inputCount := inputCount))) :
    inputCount ≤ protocol.depth := by
  have rankBound := targetMatrix_rank_le_pow_depth protocol
    (equalityTarget (inputCount := inputCount)) correct
  rw [targetMatrix_equalityTarget_eq_one inputCount] at rankBound
  have rankIdentity :
      (1 : Matrix (Fin inputCount → Bool) (Fin inputCount → Bool) ℚ).rank =
        2 ^ inputCount := by
    rw [Matrix.rank_one]
    simp [Fintype.card_bool]
  rw [rankIdentity] at rankBound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp rankBound

end DeltaCircuit.CommunicationComplexity

