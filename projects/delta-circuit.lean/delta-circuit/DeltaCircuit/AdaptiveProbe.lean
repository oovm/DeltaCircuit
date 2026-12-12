import DeltaCircuit.BudgetWitness

/-!
# 确定性自适应探针的精确商

一次询问返回一个比特。策略只能看之前得到的回答；状态记录对所有
输入同时执行同一策略的历史。免费后处理允许任意确定性解码。
-/

namespace DeltaCircuit.Probe

open Budget

variable {X Q : Type*}

abbrev History (X : Type*) := X → List Bool
abbrev Pairs (X : Type*) := X → X → Prop

def same (h : History X) : Pairs X := fun x y => h x = h y

def Ask (answer : Q → X → Bool) (h : History X) (cost : Nat) (h' : History X) : Prop :=
  cost = 1 ∧ ∃ choose : List Bool → Q, ∀ x, h' x = answer (choose (h x)) x :: h x

/-- 保留尚未被区分的输入对。每个等价类内部必须问同一个问题。 -/
def Refine (answer : Q → X → Bool) (r : Pairs X) (cost : Nat) (r' : Pairs X) : Prop :=
  cost = 1 ∧ ∃ q : X → Q, (∀ x y, r x y → q x = q y) ∧
    ∀ x y, r' x y ↔ r x y ∧ answer (q x) x = answer (q y) y

def Decodes (f : X → Bool) (h : History X) : Prop :=
  ∃ read : List Bool → Bool, ∀ x, read (h x) = f x

def Solved (f : X → Bool) (r : Pairs X) : Prop := ∀ x y, r x y → f x = f y

def Computes (answer : Q → X → Bool) (f : X → Bool) (budget : Nat) : Prop :=
  Achievable (Ask answer) (fun _ => []) (Decodes f) budget

theorem decodes_iff (f : X → Bool) (h : History X) :
    Decodes f h ↔ Solved f (same h) := by
  constructor
  · rintro ⟨read, ok⟩ x y eq
    exact (ok x).symm.trans ((congrArg read eq).trans (ok y))
  · classical
    intro ok
    refine ⟨fun l => if e : ∃ x, h x = l then f e.choose else false, ?_⟩
    intro x
    have e : ∃ y, h y = h x := ⟨x, rfl⟩
    dsimp only []
    rw [dite_eq_left e]
    exact ok _ _ e.choose_spec

theorem projects (answer : Q → X → Bool) : Projects (Ask answer) (Refine answer) same := by
  rintro h k h' ⟨rfl, choose, step⟩
  refine ⟨1, ⟨rfl, fun x => choose (h x), fun _ _ e => congrArg choose e, ?_⟩, le_rfl⟩
  intro x y
  simp only [same, step, List.cons.injEq, and_comm]

/-- 对不可达的历史任取一个问题；可达历史的选择由等价类唯一决定。 -/
theorem lifts [Nonempty X] (answer : Q → X → Bool) :
    Lifts (Ask answer) (Refine answer) same := by
  classical
  rintro h k r ⟨rfl, q, compatible, update⟩
  let choose (l : List Bool) := if e : ∃ x, h x = l then q e.choose else q (Classical.arbitrary X)
  have agree (x : X) : choose (h x) = q x := by
    have e : ∃ y, h y = h x := ⟨x, rfl⟩
    exact (dite_eq_left e).trans (compatible _ _ e.choose_spec)
  refine ⟨fun x => answer (q x) x :: h x, 1, ⟨rfl, choose, ?_⟩, ?_, le_rfl⟩
  · intro x
    rw [agree]
  · funext x y
    apply propext
    rw [update]
    simp only [same, List.cons.injEq, and_comm]

/-- 任意精确自适应布尔任务：仅观察输入对是否已被区分，就足以见证全部查询下界。 -/
theorem lower_bound_iff [Nonempty X] (answer : Q → X → Bool) (f : X → Bool) (b : Nat) :
    ¬ Computes answer f b ↔ ∃ potential,
      Witness (Refine answer) (fun _ _ => True) (Solved f) b potential := by
  have initial : same (fun _ : X => []) = (fun _ _ => True) := by
    funext x y
    simp [same]
  rw [← initial]
  exact exclusion_iff_observed_witness (projects answer) (lifts answer) (decodes_iff f)

end DeltaCircuit.Probe
