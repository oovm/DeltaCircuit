import DeltaCircuitAlgebraicComplexity.ValiantGridJoinTags

/-! Every slot placement is linked to the same exposed port. Fusing
these broadcasts gives one full-arena selector of finite cost. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
open Mixed Terminal
variable {d : ℕ} {K : Type} [Field K]

theorem hub_with_port (K : Type) [Field K] (g : Grid d) (p : Port d) :
    ∃ S : Arena d → Prop, Tagged K S ∧ S (.inr p) ∧
      ∀ i : Fin (d+1), S (.inl (i,g i)) := by
  let H := Idle.image (place g) (members d (Loop.trunk d))
  let T := Idle.image (place g) (fun i : Site d => i = .inl (endpoint p) ∨ i = .inr p)
  have h : Tagged K H :=
    ⟨_,(Supply.diagonal (K := K) (c := 1) g (Loop.trunk d) (by simp [trunk_slots])).as_single⟩
  have t : Tagged K T := ⟨_,(Supply.link (K := K) (c := 1) g p).as_single⟩
  have mem (i : Fin (d+1)) : H (.inl (i,g i)) := by
    change Idle.image (place g) _ (place g (.inl (.inl i)))
    simp [Idle.image,members,trunk_slots,i.isLt]
  have joint : T (.inl (endpoint p,g (endpoint p))) := by
    change Idle.image (place g) _ (place g (.inl (.inl (endpoint p))))
    simp [Idle.image]
  exact ⟨_,h.join t _ (mem _) joint,Or.inr (by simp [T,Idle.image,place]),
    fun i => Or.inl (mem i)⟩

theorem tag_reach (K : Type) [Field K] (p : Port d) (a : Arena d) :
    ∃ S : Arena d → Prop, Tagged K S ∧ S (.inr p) ∧ S a := by
  rcases a with ⟨i,v⟩ | q
  · obtain ⟨S,h,hp,slots⟩ := hub_with_port K (fun _ => v) p
    exact ⟨S,h,hp,slots i⟩
  · obtain ⟨S,h,hp,slots⟩ := hub_with_port K 0 p
    obtain ⟨T,t,hq,other⟩ := hub_with_port K 0 q
    exact ⟨_,h.join t _ (slots 0) (other 0),Or.inl hp,Or.inr hq⟩

theorem global_tag (K : Type) [Field K] (hd : 0 < d) :
    Tagged K (fun _ : Arena d => True) := by
  classical
  let p : Port d := (⟨0,hd⟩,false)
  have cover (s : Finset (Arena d)) :
      ∃ S : Arena d → Prop, Tagged K S ∧ S (.inr p) ∧ ∀ i ∈ s, S i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨S,h,hp,_⟩ := tag_reach K p (.inr p)
      exact ⟨S,h,hp,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨S,h,hp,m⟩ := ih
      obtain ⟨T,t,tp,ti⟩ := tag_reach K p i
      refine ⟨_,h.join t _ hp tp,Or.inl hp,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | mem
      · exact Or.inr ti
      · exact Or.inl (m j mem)
  obtain ⟨S,h,_,all⟩ := cover Finset.univ
  have eq : S = fun _ => True := funext fun i => propext (iff_true_intro (all i (Finset.mem_univ i)))
  exact eq ▸ h

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid
