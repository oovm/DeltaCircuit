import DeltaCircuitAlgebraicComplexity.ValiantEdgeCluster

/-! A family of ordinary interval partitions which passes every packed
capacity test. This statement does not supply functions for the blocks. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
open Finset
open scoped Classical

variable {d m h q w : ℕ}

/-- List the intervals in reverse order, keeping the last vertex exposed. -/
theorem intervals (S : Finset ℕ) (d : ℕ) :
    ∃ (a : List ℕ) (tail : List (List ℕ)), let l := (d :: a) :: tail
      l.flatten = (List.range (d+1)).reverse ∧ (∀ b ∈ l, b ≠ []) ∧
      l.length = ((range d) ∩ S).card + 1 ∧
      ∀ c, BlockCut.Respects c l → boundary c d ⊆ S := by
  induction d with
  | zero =>
    refine ⟨[],[],?_⟩
    simp [boundary]
  | succ d ih =>
    obtain ⟨a,tail,flat,ne,len,ok⟩ := ih
    let old := (d::a)::tail
    have order : (List.range (d+1+1)).reverse = (d+1)::old.flatten := by
      rw [List.range_succ,List.reverse_append,flat]
      rfl
    have prev : d ∉ range d ∩ S := by simp
    by_cases split : d ∈ S
    · refine ⟨[],old,?_⟩
      dsimp only
      refine ⟨by rw [order]; rfl,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|t
        · simp
        · exact ne _ t
      · rw [range_add_one,insert_inter_of_mem split,card_insert_of_notMem prev,
          List.length_cons,show old.length = _ from len]
      · intro c hc i hi
        obtain ⟨lt,diff⟩ := mem_filter.mp hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp lt)) with less|rfl
        · exact ok c (fun b hb => hc _ (List.mem_cons_of_mem _ hb))
            (mem_filter.mpr ⟨mem_range.mpr less,diff⟩)
        · exact split
    · refine ⟨d::a,tail,?_⟩
      dsimp only
      refine ⟨by rw [order]; rfl,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|t
        · simp
        · exact ne _ (List.mem_cons_of_mem _ t)
      · rw [range_add_one,insert_inter_of_notMem split]
        exact len
      · intro c hc i hi
        obtain ⟨v,hv⟩ := hc _ List.mem_cons_self
        have same : c d = c (d+1) :=
          (hv _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (hv _ List.mem_cons_self).symm
        have prior : BlockCut.Respects c old := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl|t
          · exact ⟨v,fun i h => hv _ (List.mem_cons_of_mem _ h)⟩
          · exact hc _ (List.mem_cons_of_mem _ t)
        obtain ⟨lt,diff⟩ := mem_filter.mp hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp lt)) with less|rfl
        · exact ok c prior (mem_filter.mpr ⟨mem_range.mpr less,diff⟩)
        · exact (diff same).elim

abbrev Breaks (d m : ℕ) := ↥((range d).powersetCard m)

theorem list_of_breaks (S : Breaks d m) :
    ∃ l : List (List ℕ), l.flatten.Perm (List.range (d+1)) ∧
      (∀ b ∈ l, b ≠ []) ∧ l.length = m+1 ∧
      ∀ c, BlockCut.Respects c l → boundary c d ⊆ S.val := by
  obtain ⟨sub,card⟩ := mem_powersetCard.mp S.property
  obtain ⟨a,tail,flat,ne,len,ok⟩ := intervals S.val d
  rw [inter_eq_right.mpr sub,card] at len
  exact ⟨(d::a)::tail,by rw [flat]; exact List.reverse_perm _,ne,len,ok⟩

def layout (S : Breaks d m) := (list_of_breaks S).choose

theorem valid (S : Breaks d m) :
    (layout S).flatten.Perm (List.range (d+1)) ∧
      (∀ b ∈ layout S, b ≠ []) ∧ (layout S).length = m+1 :=
  let p := (list_of_breaks S).choose_spec
  ⟨p.1,p.2.1,p.2.2.1⟩

variable {R : Type} [Fintype R]

theorem hidden (g : R → Cut) (pos : 0 < m) (long : 2*m*m ≤ d)
    (small : ∀ i, (active d g i).card ≤ h) :
    ∃ S : Breaks d m, ∀ c, BlockCut.Respects c (layout S) →
      width d g ≤ expense d g c + 2*h := by
  obtain ⟨S,sub,card,weak⟩ := weak_edges g pos long small
  let x : Breaks d m := ⟨S,mem_powersetCard.mpr ⟨sub,card⟩⟩
  exact ⟨x,fun c ok => weak c ((list_of_breaks x).choose_spec.2.2.2 c ok)⟩

abbrev Copies (d m w : ℕ) := Breaks d m × Fin (w^2)

theorem count (d m w : ℕ) : Fintype.card (Copies d m w) = d.choose m * w^2 := by
  simp [Copies,Breaks,card_powersetCard]

/-- Fix all layouts before seeing the probes. Even if each occurrence
can optimize its own cut after the probes are revealed, the capacity
inequality holds. No representation of the chain is asserted. -/
theorem barrier (pos : 0 < m) (long : 2*m*m ≤ d)
    (g : R → Cut) (small : ∀ i, (active d g i).card ≤ h)
    (base : 0 < q) (room : q^h ≤ w)
    (cuts : Copies d m w → Cut)
    (ok : ∀ j, BlockCut.Respects (cuts j) (layout j.1)) :
    q ^ width d g ≤ ∑ j, q ^ expense d g (cuts j) := by
  obtain ⟨S,weak⟩ := hidden g pos long small
  have localBound (i : Fin (w^2)) :
      q ^ width d g ≤ w^2 * q ^ expense d g (cuts (S,i)) := by
    have le := Nat.pow_le_pow_right base (weak _ (ok (S,i)))
    rw [pow_add,Nat.mul_comm 2 h,pow_mul,mul_comm] at le
    exact le.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left room 2))
  have wp : 0 < w^2 := pow_pos (lt_of_lt_of_le (pow_pos base _) room) _
  rw [Fintype.sum_prod_type]
  apply le_trans _ (single_le_sum (f := fun x : Breaks d m =>
    ∑ i, q ^ expense d g (cuts (x,i))) (fun _ _ => Nat.zero_le _) (mem_univ S))
  apply Nat.le_of_mul_le_mul_left _ wp
  rw [mul_sum]
  have hsum := sum_le_sum (s := univ) (fun i _ => localBound i)
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using hsum

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.EdgeProbe
