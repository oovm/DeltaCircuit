import DeltaCircuitAlgebraicComplexity.ValiantSweepPortDifference

/-! Inject the test alphabet into three disjoint copies in the source.
Taking all port differences keeps the target and every separated budget.
All nonempty replacement patterns refer only to genuine wrong inputs. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
open Finset Live
open scoped Classical

structure PortCode (X W : Type) where
  plain : X ↪ W
  left : W ↪ W
  right : W ↪ W
  apartL : ∀ x y, left (plain x) ≠ plain y
  apartR : ∀ x y, plain x ≠ right (plain y)
  apartLR : ∀ x y, left (plain x) ≠ right (plain y)

variable {W X K I : Type} [Field K] {d b : ℕ} {c : Side} {F G : Ports W d → K}

def plainPorts (C : PortCode X W) (z : Ports X d) : Ports W d :=
  (fun i => C.plain (z.1 i),fun i => C.plain (z.2 i))

def contrast (C : PortCode X W) (F : Ports W d → K) (z : Ports X d) :=
  portDelta C.left C.right (allPins d) F (plainPorts C z)

def encodedAt (C : PortCode X W) (z : Ports X d) (T : Finset (Pin d)) : Ports W d :=
  (fun i => if (i,false) ∈ T then C.left (C.plain (z.1 i)) else C.plain (z.1 i),
   fun i => if (i,true) ∈ T then C.right (C.plain (z.2 i)) else C.plain (z.2 i))

theorem code_off (C : PortCode X W) (z : Ports X d) (T : Finset (Pin d)) :
    Off (encodedAt C z T) ↔ Off z ∨ T.Nonempty := by
  have same (h : ¬ Off (encodedAt C z T)) (i : Fin d) :
      (i,false) ∉ T ∧ (i,true) ∉ T ∧ z.1 i = z.2 i := by
    have eq := congrFun (not_not.mp h) i
    by_cases l : (i,false) ∈ T <;> by_cases r : (i,true) ∈ T <;>
      simp [encodedAt,l,r,C.apartL,C.apartR,C.apartLR] at eq ⊢
    exact eq
  constructor
  · intro h
    by_contra! bad
    have e := bad.2
    apply h
    have a := not_not.mp bad.1
    simp [encodedAt,e,a]
  · intro h hn
    have good := same (not_not.mpr hn)
    rcases h with off | ⟨⟨i,t⟩,ht⟩
    · exact off (funext fun i => (good i).2.2)
    · cases t
      · exact (good i).1 ht
      · exact (good i).2.1 ht

theorem code_delta (C : PortCode X W) (z : Ports X d) (F : Ports W d → K) :
    contrast C F z = ∑ T ∈ (univ : Finset (Pin d)).powerset,
      (-1 : K)^T.card * F (encodedAt C z T) := by
  have aux (l : List (Pin d)) (nd : l.Nodup) (U : Finset (Pin d))
      (out : ∀ i ∈ l, i ∉ U) :
      portDelta C.left C.right l F (encodedAt C z U) =
        ∑ T ∈ l.toFinset.powerset, (-1 : K)^T.card * F (encodedAt C z (T ∪ U)) := by
    induction l generalizing U with
    | nil => simp [portDelta]
    | cons i l ih =>
      obtain ⟨hi,rest⟩ := List.nodup_cons.mp nd
      have miss := out i List.mem_cons_self
      have tail (j) (h : j ∈ l) := out j (List.mem_cons_of_mem _ h)
      have ins (j) (h : j ∈ l) : j ∉ insert i U :=
        fun hj => (mem_insert.mp hj).elim (fun eq => hi (eq ▸ h)) (tail j h)
      have pin_eq : pin C.left C.right i (encodedAt C z U) = encodedAt C z (insert i U) := by
        apply Prod.ext <;> funext j <;> simp only [pin,encodedAt,mem_insert] <;>
          split_ifs <;> grind
      have hk : i ∉ l.toFinset := by simpa using hi
      simp only [portDelta,pin_eq,ih rest U tail,ih rest (insert i U) ins,List.toFinset_cons]
      rw [sum_powerset_insert hk,sub_eq_add_neg,← sum_neg_distrib]
      have diff : (∑ T ∈ l.toFinset.powerset,
          (-1 : K)^(insert i T).card * F (encodedAt C z (insert i T ∪ U))) =
          ∑ T ∈ l.toFinset.powerset, -((-1 : K)^T.card * F (encodedAt C z (T ∪ insert i U))) := by
        apply sum_congr rfl
        intro T hT
        have no : i ∉ T := fun h => hk (mem_powerset.mp hT h)
        have eq : insert i T ∪ U = T ∪ insert i U := by ext; simp
        rw [eq,card_insert_of_notMem no,pow_succ]
        ring
      rw [diff]
  have h := aux (allPins d) (Finset.nodup_toList _) ∅ (by simp)
  have plain : encodedAt C z ∅ = plainPorts C z := by simp [encodedAt,plainPorts]
  rw [plain] at h
  simpa only [contrast,allPins,toList_toFinset,union_empty] using h

theorem code_read (C : PortCode X W) (low : Readable c b F) :
    Readable c b (contrast C F) := by
  obtain ⟨t,le,rep⟩ := low
  refine ⟨t,le,?_⟩
  have cost := portDelta_separated C.left C.right (allPins d) rep
  convert pull_table cost (plainPorts C) (plainPorts C) using 1
  funext x y
  change portDelta _ _ _ _ (plainPorts C (join c x y)) =
    portDelta _ _ _ _ (join c (plainPorts C x) (plainPorts C y))
  have h : plainPorts C (join c x y) = join c (plainPorts C x) (plainPorts C y) := by
    apply Prod.ext <;> funext i <;> simp only [plainPorts,join] <;> split <;> rfl
  rw [h]

theorem code_target (C : PortCode X W) {G : Ports W d → K}
    (quiet : ∀ z, Off z → G z = 0) (z : Ports X d) :
    contrast C G z = G (plainPorts C z) := by
  rw [code_delta,sum_eq_single ∅]
  · simp [encodedAt,plainPorts]
  · intro T _ ne
    rw [quiet _ ((code_off C z T).mpr (Or.inr (nonempty_iff_ne_empty.mpr ne))),mul_zero]
  · simp

theorem code_blind (C : PortCode X W) (i : Pin d)
    (blind : ∀ z, F (pin C.left C.right i z) = F z) :
    contrast C F = 0 := funext fun z => portDelta_blind (by simp [allPins] : i ∈ allPins d) blind _

theorem code_total [Fintype I] (C : PortCode X W) (f : I → Ports W d → K) (z : Ports X d) :
    ∑ i, contrast C (f i) z = contrast C (fun x => ∑ i, f i x) z :=
  (portDelta_sum C.left C.right (allPins d) f univ (plainPorts C z)).symm

theorem code_recover (C : PortCode X W) {z z' : Ports X d} {T T' : Finset (Pin d)}
    (eq : encodedAt C z T = encodedAt C z' T') : z = z' := by
  apply Prod.ext <;> funext i
  · have h := congrFun (congrArg Prod.fst eq) i
    by_cases a : (i,false) ∈ T <;> by_cases b : (i,false) ∈ T' <;>
      simp [encodedAt,a,b,C.apartL,Ne.symm (C.apartL (z'.1 i) (z.1 i))] at h
    all_goals exact h
  · have h := congrFun (congrArg Prod.snd eq) i
    by_cases a : (i,true) ∈ T <;> by_cases b : (i,true) ∈ T' <;>
      simp [encodedAt,a,b,C.apartR,Ne.symm (C.apartR (z'.2 i) (z.2 i))] at h
    all_goals exact h

theorem code_agree (C : PortCode X W) (same : ∀ z, Off z → F z = G z)
    (z : Ports X d) (bad : Off z) : contrast C F z = contrast C G z := by
  rw [code_delta,code_delta]
  exact sum_congr rfl fun T _ => by rw [same _ ((code_off C z T).mpr (.inl bad))]

theorem code_fresh [Fintype X] (C : PortCode X W) (T : Finset (Fin d))
    (E : Finset (Ports W d)) (small : E.card < (missesOn (contrast C F) (contrast C G) T).card) :
    ∃ z : Ports X d, Off z ∧ breaksAt z = T ∧ contrast C F z ≠ contrast C G z ∧
      (∀ U, encodedAt C z U ∉ E) ∧ ∃ U, Off (encodedAt C z U) ∧
        F (encodedAt C z U) ≠ G (encodedAt C z U) := by
  have pick : ∃ z ∈ missesOn (contrast C F) (contrast C G) T, ∀ U, encodedAt C z U ∉ E := by
    by_contra! cover
    choose! t hit using cover
    apply small.not_ge
    exact card_le_card_of_injOn (fun z => encodedAt C z (t z)) (fun z h => hit z h)
      (fun _ _ _ _ eq => code_recover C eq)
  obtain ⟨z,hz,clear⟩ := pick
  obtain ⟨off,eq,ne⟩ := (mem_filter.mp hz).2
  refine ⟨z,off,eq,ne,clear,?_⟩
  by_contra! all
  apply ne
  rw [code_delta,code_delta]
  exact sum_congr rfl fun U _ => by rw [all _ ((code_off C z U).mpr (.inl off))]

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Sweep
