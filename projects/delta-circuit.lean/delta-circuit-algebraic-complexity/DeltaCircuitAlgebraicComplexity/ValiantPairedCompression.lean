import DeltaCircuitAlgebraicComplexity.ValiantMixedTransfer

/-! Opposite perturbations of a single implementation. Once the two
middle terms vanish, the remaining rank comparison is two-sided. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
open Matrix
open scoped Kronecker

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

theorem rank_balance (A B : EndMat V K) :
    A.rank ≤ B.rank + (A+B).rank ∧ B.rank ≤ A.rank + (A+B).rank := by
  have u := rank_plus (-B) (A+B)
  have v := rank_plus (-A) (A+B)
  rw [show -B+(A+B) = A by abel] at u
  rw [show -A+(A+B) = B by abel] at v
  exact ⟨u.trans (Nat.add_le_add (minus_rank B) le_rfl),
    v.trans (Nat.add_le_add (minus_rank A) le_rfl)⟩

/-- X and Y may depend on the whole candidate, but must be the same in
all four summands. No invertibility or commutation of X and Y is needed. -/
theorem opposite (P Q F G H Z X Y : EndMat V K)
    (total : F+G+H+Z = 1) (comm : P*Q = Q*P) (f : P*F = F*P) (g : Q*G = G*Q)
    (a : X*(P*H*Q)*Y = 0) (b : X*(Q*H*P)*Y = 0) :
    let A := X*(P*Q*H)*Y
    let B := X*(H*(P*Q))*Y
    (A+B).rank ≤ 4*Z.rank ∧
    A.rank ≤ B.rank + 4*Z.rank ∧ B.rank ≤ A.rank + 4*Z.rank := by
  intro A B
  have eq : X*delta P (delta Q H)*Y = A+B := by
    have e : delta P (delta Q H) = P*Q*H - P*H*Q - Q*H*P + H*(P*Q) := by
      simp only [delta,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
      rw [comm]
      abel
    rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.sub_mul,a,b,sub_zero,sub_zero]
  have h := (rank_mul_le_left (X*delta P (delta Q H)) Y).trans
    ((rank_mul_le_right _ _).trans (mixed_rank P Q F G H Z total comm f g))
  rw [eq] at h
  obtain ⟨l,r⟩ := rank_balance A B
  exact ⟨h,l.trans (Nat.add_le_add le_rfl h),r.trans (Nat.add_le_add le_rfl h)⟩

omit [DecidableEq V] in
/-- A mismatch can also be detected inside equal-rank terms:
the second term must cover the first term modulo the same error. -/
theorem exclusive (A B L R : EndMat V K) (b : ℕ)
    (cost : (A+B).rank ≤ b) (kill : L*B*R = 0) :
    (L*A*R).rank ≤ b := by
  have h := (rank_mul_le_left (L*(A+B)) R).trans ((rank_mul_le_right _ _).trans cost)
  rwa [Matrix.mul_add,Matrix.add_mul,kill,add_zero] at h

def gate (P U : EndMat V K) := (1-U)*P*U

theorem split_transfer (U V' R S : EndMat V K) (H : Op V K)
    (u : H*((1 : EndMat V K) ⊗ₖ S) = (U ⊗ₖ (1 : EndMat V K))*H)
    (v : H*(R ⊗ₖ (1 : EndMat V K)) = ((1 : EndMat V K) ⊗ₖ V')*H) :
    H*(R ⊗ₖ S) = (U ⊗ₖ V')*H ∧
    ((1-U) ⊗ₖ (1-V'))*H = H*((1-R) ⊗ₖ (1-S)) := by
  have first : H*(R ⊗ₖ S) = (U ⊗ₖ V')*H := by
    have e : R ⊗ₖ S = ((1 : EndMat V K) ⊗ₖ S) * (R ⊗ₖ (1 : EndMat V K)) := by
      rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rw [e,← Matrix.mul_assoc,u,Matrix.mul_assoc,v,← Matrix.mul_assoc,
      ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have sub (A B : EndMat V K) :
      (1-A) ⊗ₖ (1-B) = 1 - (A ⊗ₖ (1 : EndMat V K)) -
        ((1 : EndMat V K) ⊗ₖ B) + (A ⊗ₖ B) := by
    rw [← one_kronecker_one (m := V) (n := V)]
    ext i j
    simp only [kroneckerMap_apply,Matrix.sub_apply,Matrix.add_apply]
    ring
  refine ⟨first,?_⟩
  rw [sub,sub R S,Matrix.add_mul,Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,u,v,first,sub_right_comm]

theorem crossed_gates (P Q U V' R S : EndMat V K) (F G H Z : Op V K)
    (total : F+G+H+Z = 1)
    (f : (P ⊗ₖ (1 : EndMat V K))*F = F*(P ⊗ₖ (1 : EndMat V K)))
    (g : ((1 : EndMat V K) ⊗ₖ Q)*G = G*((1 : EndMat V K) ⊗ₖ Q))
    (u : H*((1 : EndMat V K) ⊗ₖ S) = (U ⊗ₖ (1 : EndMat V K))*H)
    (v : H*(R ⊗ₖ (1 : EndMat V K)) = ((1 : EndMat V K) ⊗ₖ V')*H)
    (uu : U*U = U) (vv : V'*V' = V') :
    ((gate P U ⊗ₖ gate Q V')*H + H*(gate P R ⊗ₖ gate Q S)).rank ≤ 4*Z.rank := by
  let I := (1 : EndMat V K)
  let L := P ⊗ₖ I
  let M := I ⊗ₖ Q
  let X := (1-U) ⊗ₖ (1-V')
  let Y := R ⊗ₖ S
  have commute : L*M = M*L := by
    simp only [L,M,I,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have a : X*(L*H*M)*Y = 0 := by
    have w : M*Y = (R ⊗ₖ I)*(I ⊗ₖ (Q*S)) := by
      simp only [M,Y,I,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [Matrix.mul_assoc X,Matrix.mul_assoc L H M,Matrix.mul_assoc L,
      Matrix.mul_assoc H,w,← Matrix.mul_assoc H,v,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    simp only [X,L,I,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.sub_mul, vv, sub_self, kronecker_zero,Matrix.zero_mul]
  have b : X*(M*H*L)*Y = 0 := by
    have w : L*Y = (I ⊗ₖ S)*((P*R) ⊗ₖ I) := by
      simp only [L,Y,I,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    rw [Matrix.mul_assoc X,Matrix.mul_assoc M H L,Matrix.mul_assoc M,
      Matrix.mul_assoc H,w,← Matrix.mul_assoc H,u,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc]
    simp only [X,M,I,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.sub_mul, uu, sub_self, zero_kronecker,Matrix.zero_mul]
  have z := (opposite L M F G H Z X Y total commute f g a b).1
  obtain ⟨h₁,h₂⟩ := split_transfer U V' R S H u v
  have first : X*(L*M*H)*Y = (gate P U ⊗ₖ gate Q V')*H := by
    rw [← Matrix.mul_assoc X,Matrix.mul_assoc _ H, show H*Y = _ from h₁,← Matrix.mul_assoc]
    simp only [X,L,M,I,gate,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  have last : X*(H*(L*M))*Y = H*(gate P R ⊗ₖ gate Q S) := by
    rw [← Matrix.mul_assoc X,show X*H = _ from h₂,Matrix.mul_assoc H,Matrix.mul_assoc H]
    simp only [L,M,I,Y,gate,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rwa [first,last] at z

theorem product_balance (A B C D : EndMat V K) (H J : Op V K) (b : ℕ)
    (hj : H*J = 1) (jh : J*H = 1)
    (cost : ((A ⊗ₖ B)*H + H*(C ⊗ₖ D)).rank ≤ b) :
    A.rank*B.rank ≤ C.rank*D.rank + b ∧ C.rank*D.rank ≤ A.rank*B.rank + b := by
  have l : ((A ⊗ₖ B)*H).rank = A.rank*B.rank := by
    rw [← rank_product]
    apply le_antisymm (rank_mul_le_left _ _)
    have u := rank_mul_le_left ((A ⊗ₖ B)*H) J
    rwa [Matrix.mul_assoc,hj,Matrix.mul_one] at u
  have r : (H*(C ⊗ₖ D)).rank = C.rank*D.rank := by
    rw [← rank_product]
    apply le_antisymm (rank_mul_le_right _ _)
    have u := rank_mul_le_right J (H*(C ⊗ₖ D))
    rwa [← Matrix.mul_assoc,jh,Matrix.one_mul] at u
  obtain ⟨x,y⟩ := rank_balance ((A ⊗ₖ B)*H) (H*(C ⊗ₖ D))
  rw [← l,← r]
  exact ⟨x.trans (Nat.add_le_add le_rfl cost),y.trans (Nat.add_le_add le_rfl cost)⟩

/-- Select independent input and output windows in the same sum.
Each window may cross sides, or stay on the same side. -/
theorem window_balance (A B C D L M N O L' M' N' O' : EndMat V K)
    (H J : Op V K) (b : ℕ) (hj : H*J = 1) (jh : J*H = 1)
    (cost : ((A ⊗ₖ B)*H + H*(C ⊗ₖ D)).rank ≤ b)
    (left : (L ⊗ₖ M)*H = H*(L' ⊗ₖ M'))
    (right : (N ⊗ₖ O)*H = H*(N' ⊗ₖ O')) :
    let u := (L*A*N).rank*(M*B*O).rank
    let v := (L'*C*N').rank*(M'*D*O').rank
    u ≤ v + b ∧ v ≤ u + b := by
  let X := L ⊗ₖ M
  let Y := N' ⊗ₖ O'
  let F := (A ⊗ₖ B)*H
  let G := H*(C ⊗ₖ D)
  have a : X*F*Y = ((L*A*N) ⊗ₖ (M*B*O))*H := by
    unfold X F Y
    rw [← Matrix.mul_assoc,Matrix.mul_assoc _ H,← right,← Matrix.mul_assoc,
      ← mul_kronecker_mul,← mul_kronecker_mul]
  have c : X*G*Y = H*((L'*C*N') ⊗ₖ (M'*D*O')) := by
    unfold X G Y
    rw [← Matrix.mul_assoc,left,Matrix.mul_assoc H,Matrix.mul_assoc H,
      ← mul_kronecker_mul,← mul_kronecker_mul]
  have z := (rank_mul_le_left (X*(F+G)) Y).trans ((rank_mul_le_right _ _).trans cost)
  rw [Matrix.mul_add,Matrix.add_mul,a,c] at z
  exact product_balance _ _ _ _ H J b hj jh z

end DeltaCircuit.AlgebraicComplexity.Valiant.Chain.Network.Grid.CrossRead
