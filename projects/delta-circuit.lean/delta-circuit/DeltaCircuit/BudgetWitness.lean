import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Card

/-!
# 合法步骤、可达性与下界见证

状态描述一种实现对所有输入的行为。边由模型给出，可以依状态决定是否允许；
零费用边也要满足局部不等式。终点谓词一次性检验整个实现的正确性。
-/

namespace DeltaCircuit.Budget

variable {S T : Type*}

/-- 一条有限执行的实际费用，包括任意多个免费步骤。 -/
inductive Run (edge : S → Nat → S → Prop) (start : S) : S → Nat → Prop
  | initial : Run edge start start 0
  | extend {s t : S} {n k : Nat} :
      Run edge start s n → edge s k t → Run edge start t (n + k)

variable {edge : S → Nat → S → Prop} {start : S} {goal : S → Prop} {b : Nat}

def Achievable (edge : S → Nat → S → Prop) (start : S) (goal : S → Prop) (b : Nat) : Prop :=
  ∃ t n, Run edge start t n ∧ goal t ∧ n ≤ b

/-- 只检查初态、单步及终态，不量化完整程序。 -/
structure Witness (edge : S → Nat → S → Prop) (start : S) (goal : S → Prop)
    (b : Nat) (potential : S → Nat) : Prop where
  initial : potential start = 0
  step : ∀ ⦃s k t⦄, edge s k t → potential t ≤ potential s + k
  terminal : ∀ ⦃t⦄, goal t → b < potential t

theorem Run.bound {potential : S → Nat} {t : S} {n : Nat}
    (run : Run edge start t n) (initial : potential start = 0)
    (step : ∀ ⦃s k u⦄, edge s k u → potential u ≤ potential s + k) : potential t ≤ n := by
  induction run with
  | initial => exact initial.le
  | extend _ move ih => exact (step move).trans (Nat.add_le_add_right ih _)

theorem Witness.excludes {potential : S → Nat} (h : Witness edge start goal b potential) :
    ¬ Achievable edge start goal b := by
  rintro ⟨t, n, run, done, cheap⟩
  exact (Nat.not_lt_of_le ((run.bound h.initial h.step).trans cheap)) (h.terminal done)

/-- 截断保证最小值总存在，不要求有限状态、正边权或目标可达。 -/
private theorem candidate (edge : S → Nat → S → Prop) (start t : S) (cap : Nat) :
    ∃ n, Run edge start t n ∨ n = cap := ⟨cap, Or.inr rfl⟩

open Classical in
noncomputable def distance (edge : S → Nat → S → Prop) (start : S) (cap : Nat) (t : S) : Nat :=
  Nat.find (candidate edge start t cap)

theorem distance_witness (excluded : ¬ Achievable edge start goal b) :
    Witness edge start goal b (distance edge start (b + 1)) := by
  classical
  have upper (t : S) (n : Nat) (h : Run edge start t n ∨ n = b + 1) :
      distance edge start (b + 1) t ≤ n :=
    Nat.find_min' (candidate edge start t (b + 1)) h
  have spec (t : S) : Run edge start t (distance edge start (b + 1) t) ∨
      distance edge start (b + 1) t = b + 1 :=
    Nat.find_spec (candidate edge start t (b + 1))
  constructor
  · exact Nat.eq_zero_of_le_zero (upper _ _ (.inl .initial))
  · intro s k t e
    rcases spec s with run | capped
    · exact upper _ _ (.inl (run.extend e))
    · rw [capped]
      exact (upper t _ (.inr rfl)).trans (Nat.le_add_right _ _)
  · intro t done
    rcases spec t with run | capped
    · exact Nat.lt_of_not_ge fun cheap => excluded ⟨t, _, run, done, cheap⟩
    · exact capped.symm ▸ Nat.lt_succ_self b

/-- 精确对偶：对任意自然数预算，不可实现当且仅当存在局部势函数。 -/
theorem exclusion_iff_witness :
    ¬ Achievable edge start goal b ↔ ∃ potential, Witness edge start goal b potential :=
  ⟨fun h => ⟨_, distance_witness h⟩, fun ⟨_, h⟩ => h.excludes⟩

/-- 忘掉部分状态后得到的每条具体边须在观测模型中可模拟，费用不能增加。 -/
def Projects (edge : S → Nat → S → Prop) (abstractEdge : T → Nat → T → Prop)
    (view : S → T) : Prop :=
  ∀ ⦃s k t⦄, edge s k t → ∃ j, abstractEdge (view s) j (view t) ∧ j ≤ k

/-- 观测模型中的下界可沿模拟拉回，即使它包含额外路径。 -/
theorem Witness.pullback {abstractEdge : T → Nat → T → Prop} {view : S → T}
    {accept : T → Prop} {potential : T → Nat}
    (h : Witness abstractEdge (view start) accept b potential)
    (projects : Projects edge abstractEdge view) (sound : ∀ s, goal s → accept (view s)) :
    Witness edge start goal b (potential ∘ view) := by
  refine ⟨h.initial, ?_, fun {t} done => h.terminal (sound t done)⟩
  intro s k t e
  obtain ⟨j, move, le⟩ := projects e
  exact (h.step move).trans (Nat.add_le_add_left le _)

/-- 若每一条观测边从任一代表元均可提升，抽象执行就不会拼出虚假的廉价路径。 -/
def Lifts (edge : S → Nat → S → Prop) (abstractEdge : T → Nat → T → Prop)
    (view : S → T) : Prop :=
  ∀ s k v, abstractEdge (view s) k v → ∃ t j, edge s j t ∧ view t = v ∧ j ≤ k

theorem Run.lift {abstractEdge : T → Nat → T → Prop} {view : S → T} {v : T} {n : Nat}
    (lifts : Lifts edge abstractEdge view) (run : Run abstractEdge (view start) v n) :
    ∃ t j, Run edge start t j ∧ view t = v ∧ j ≤ n := by
  induction run with
  | initial => exact ⟨_, _, .initial, rfl, Nat.le_refl _⟩
  | extend _ move ih =>
    obtain ⟨s, i, path, rfl, bound⟩ := ih
    obtain ⟨t, j, e, rfl, cheap⟩ := lifts s _ _ move
    exact ⟨_, _, path.extend e, rfl, Nat.add_le_add bound cheap⟩

/-- 精确观测的充分条件：局部模拟、逐代表元提升、正确性由观测决定。
    此时只看观测就足以见证所有预算分离。 -/
theorem exclusion_iff_observed_witness {abstractEdge : T → Nat → T → Prop}
    {view : S → T} {accept : T → Prop} (projects : Projects edge abstractEdge view)
    (lifts : Lifts edge abstractEdge view) (terminal : ∀ s, goal s ↔ accept (view s)) :
    ¬ Achievable edge start goal b ↔
      ∃ potential, Witness abstractEdge (view start) accept b potential := by
  constructor
  · intro excluded
    apply exclusion_iff_witness.mp
    rintro ⟨v, n, run, done, cheap⟩
    obtain ⟨s, j, path, rfl, le⟩ := run.lift lifts
    exact excluded ⟨s, j, path, (terminal s).mpr done, le.trans cheap⟩
  · rintro ⟨_, h⟩
    exact (h.pullback projects (fun s => (terminal s).mp)).excludes

end DeltaCircuit.Budget
