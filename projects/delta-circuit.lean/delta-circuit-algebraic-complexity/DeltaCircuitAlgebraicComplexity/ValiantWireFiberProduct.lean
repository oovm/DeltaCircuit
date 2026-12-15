import DeltaCircuitAlgebraicComplexity.ValiantWireFiberMask

/-! On a pinned outside fiber, a native product stays a single product
if one of its two factors has no unpinned arguments outside the block. -/

noncomputable section
namespace DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
open Finset
open scoped Classical

variable {K E I : Type} [Field K] [Fintype E] [Fintype I] {m w : ℕ}
  {o : Input E w} {a : I → Ends E Bool} {u v : I → Table E K w}

/-- b = true singles out the first factor, b = false the second. -/
def held (J : Set E) (p c : Ends E Bool) (b : Bool) : Prop :=
  (∀ e ∉ J, c.1 e = !b → p.1 e = false) ∧
  (∀ e ∉ J, c.2 e = !b → p.2 e = false)

def arg (c : Ends E Bool) (o z : Input E w) (b : Bool) :=
  if b then splice c z o else splice c o z

omit [Fintype E] in
theorem held_arg (J : Set E) (p c : Ends E Bool) (b : Bool) (pin : held J p c b)
    (x z : Input E w) (eq : splice p z o = x) (s : Input E w) :
    arg c o (install J s z) b = arg c o (install J s x) b := by
  subst x
  apply Prod.ext <;> funext e
  · by_cases he : e ∈ J
    · cases b <;> simp [arg,splice,install,he]
    · have rest := pin.1 e he
      cases b <;> cases t : c.1 e <;> simp [t] at rest <;> simp [arg,install,splice,he,t,rest]
  · by_cases he : e ∈ J
    · cases b <;> simp [arg,splice,install,he]
    · have rest := pin.2 e he
      cases b <;> cases t : c.2 e <;> simp [t] at rest <;> simp [arg,install,splice,he,t,rest]

def fiberMap (J : Set E) (p : Ends E Bool) (o x : Input E w)
    (φ : Table E K w →ₗ[K] K) : Table E K w →ₗ[K] Table E K w where
  toFun F s := φ (restrictFiber p o x (reinsert J s F))
  map_add' F G := by funext s; simp
  map_smul' d F := by funext s; simp

theorem fiber_product (J : Set E) (p c : Ends E Bool) (b : Bool) (pin : held J p c b)
    (x : Input E w) (φ : Table E K w →ₗ[K] K) (f g : Table E K w) :
    ∃ L R, fiberMap J p o x φ (piece c o f g) = piece c o L R := by
  let single := fun (y : Input E w) => if b then f (arg c o (install J y x) b)
    else g (arg c o (install J y x) b)
  let other := fun (t : Input E w) => if b then g (arg c o t (!b)) else f (arg c o t (!b))
  let folded := fiberMap J p o x φ other
  refine ⟨if b then single else folded,if b then folded else single,?_⟩
  funext s
  have pull : restrictFiber p o x (reinsert J s (piece c o f g)) =
      single s • restrictFiber p o x (reinsert J s other) := by
    funext z
    by_cases eq : splice p z o = x
    · have fixed := held_arg J p c b pin x z eq s
      cases b <;> simp [arg] at fixed <;>
        simp [single,other,arg,restrictFiber,reinsert,piece,eq,fixed,mul_assoc,mul_left_comm,mul_comm]
    · simp [restrictFiber,eq]
  have sink (r : Input E w) (d : Bool) (z : Input E w) :
      arg c o (install J (arg c o r d) z) d = arg c o (install J r z) d := by
    apply Prod.ext <;> funext e <;> by_cases he : e ∈ J <;> cases d <;>
      simp [arg,install,splice,he] <;> grind
  have static : single (arg c o s b) = single s := by simp only [single,sink]
  have moving : folded (arg c o s (!b)) = folded s := by
    change φ (restrictFiber p o x (reinsert J _ other)) = φ (restrictFiber p o x (reinsert J _ other))
    congr 2
    funext z
    simp only [reinsert,LinearMap.coe_mk,AddHom.coe_mk,other,sink]
  change φ (restrictFiber p o x (reinsert J s (piece c o f g))) = _
  rw [pull,map_smul,smul_eq_mul]
  change single s * folded s = _
  cases b <;> simp [arg] at static moving <;> simp [piece,static,moving,mul_comm]

end DeltaCircuit.AlgebraicComplexity.Valiant.Branch.Optimal
