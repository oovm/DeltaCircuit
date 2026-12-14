import DeltaCircuitAlgebraicComplexity.ValiantGridCommonMessage

/-! Straight cuts of a square grid. A known cut tests a single strip of
edges. All strips together test each edge exactly once. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
open scoped Classical

abbrev Strip (n : ℕ) := Bool × Fin n

variable {n : ℕ}

def straight (s : Strip n) (v : Vertex n) : Bool :=
  decide ((if s.1 then v.2 else v.1).val ≤ s.2.val)

theorem straight_cross (s : Strip n) (a : Edge n) :
    cross (straight s) a ↔ (a.1,a.2.1) = s := by
  rcases s with ⟨ax,i⟩
  rcases a with ⟨ay,j,k⟩
  cases ax <;> cases ay <;> simp [cross,straight,source,target,point,Fin.ext_iff] <;> omega

def stripEquiv (s : Strip n) : Boundary (straight s) ≃ Fin (n+1) where
  toFun a := a.val.2.2
  invFun j := ⟨(s.1,s.2,j),(straight_cross _ _).mpr rfl⟩
  left_inv a := by
    obtain ⟨⟨axis,i,j⟩,h⟩ := a
    obtain rfl := (straight_cross _ _).mp h
    rfl
  right_inv _ := rfl

theorem strip_size (s : Strip n) : Fintype.card (Boundary (straight s)) = n+1 :=
  (Fintype.card_congr (stripEquiv s)).trans (Fintype.card_fin _)

def allEquiv (n : ℕ) : Observed (straight (n := n)) ≃ Edge n where
  toFun a := a.val
  invFun a := ⟨a,_,(straight_cross _ a).mpr rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem all_size (n : ℕ) :
    Fintype.card (Observed (straight (n := n))) = 2*n*(n+1) := by
  rw [Fintype.card_congr (allEquiv n)]
  simp [Edge,mul_assoc]

theorem straight_injective {K B : Type} [Field K] (send : Assignment n → B)
    (reply : B → Strip n → Assignment n → K) (ok : Common straight send reply) :
    Function.Injective send := by
  intro x y h
  have same := (common_iff straight K send).mp ⟨reply,ok⟩ x y h
  funext a
  exact congrFun same ((allEquiv n).symm a)

theorem straight_gap (K : Type) [Field K] (n : ℕ) (hn : 0 < n) :
    (∀ s : Strip n, ∃ send : Assignment n → Fin (2^(n+1)),
      ∃ reply : Fin (2^(n+1)) → Assignment n → K, Answers (straight s) send reply) ∧
    ¬ ∃ send : Assignment n → Fin (2^(n+1)),
      ∃ reply : Fin (2^(n+1)) → Strip n → Assignment n → K, Common straight send reply := by
  constructor
  · intro s
    obtain ⟨r,ok⟩ := message_upper K (straight s)
    let e := Fintype.equivFinOfCardEq
      (show Fintype.card (Message (straight s)) = 2^(n+1) by simp [Message,strip_size])
    exact ⟨e ∘ restrict (straight s),r ∘ e.symm,fun x y => by simpa using ok x y⟩
  · rintro ⟨send,reply,ok⟩
    have hc : 2 ^ (2*n*(n+1)) ≤ 2^(n+1) := by
      simpa [Assignment,Edge,mul_assoc] using
        Fintype.card_le_of_injective _ (straight_injective send reply ok)
    have lt : n+1 < 2*n*(n+1) := by nlinarith
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge hc

end DeltaCircuit.AlgebraicComplexity.Valiant.SquareGrid
