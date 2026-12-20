module
public import LiftingProblem.BT3FiberPower

/-! # B. Transport of isomorphisms to matrix equations -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}
open LiftingProblem.BT3.FinitePart.Subspace

variable {n c : ℕ}
variable [IsSepClosed k] (t : Torsion C) (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (nf : FiberNF C W B U)

theorem take_action (p : Residue U) (x : Fin n → Fiber B F U) (i : Fin n) :
    takeCoord B F U n (action ra (t.power a n) m (F.power n) p (assemble B F U n x)) i =
    action ra a m F p (x i) := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective p
  exact (fiber_commute (seen_out B F i) f (assemble B F U n x)).trans
    (congrArg (rightOp B F U f) (congrFun (take_assemble x) i))

include t nf in
theorem matrix_orbits (x : ℕ → Fin c → Fin n → Fiber B F U) :
    ∃ e : ℕ ↪ ℕ, ∀ i j, ∃ (r : (Square (corner B F) n)ˣ) (s : Square (Residue U) c),
      ∀ b z, ∑ y, cornerAction B F U (r.val z y) (x (e j) b y) =
        ∑ l, action ra a m F (s b l) (x (e i) l z) := by
  let v := fun i b ↦ assemble B F U n (x i b)
  let L := fun i ↦ generatedPiece ra (t.power a n) m (v i)
  obtain ⟨e,h⟩ := fiber_repeat (t.power a n) nf L
  refine ⟨e,fun i j ↦ ?_⟩
  obtain ⟨g,⟨p,q⟩,w,_⟩ := h j i
  let u := cornerUnit g p w
  let d := action ra (t.power a n) m (F.power n)
  have gen (b : Fin c) : ∃ f : Fin c → Residue U,
      ∑ l, d (f l) (v (e i) l) = cornerAction B (F.power n) U u.val (v (e j) b) :=
    q _ (generator_mem d (v (e j)) b)
  choose s hs using gen
  refine ⟨Units.map (blocks B F n).toMonoidHom u,Matrix.of s,fun b z ↦ ?_⟩
  refine (blocks_act u.val (x (e j) b) z).symm.trans ?_
  have eq := congrFun (congrArg (takeCoord B F U n) (hs b).symm) z
  rw [map_sum,Finset.sum_apply] at eq
  exact eq.trans (Finset.sum_congr rfl fun l _ ↦ take_action t ra a m (s b l) (x (e i) l) z)


variable {L D E : Type u} [Field L] [Field D] [Field E]
  [Algebra k L] [Algebra k D] [Algebra k E] {w : ℕ}

/-- Lifts and coordinate maps for a split layer. Neither lift nor
projection is required to be equivariant on the whole fiber. -/
structure LayerModel (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (F : Family W X)
    (i : L →ₐ[k] E) (j : D →ₐ[k] E) (w : ℕ) where
  head : corner B F →ₐ[k] L
  scal : Residue U →ₐ[k] D
  lift : (Fin w → E) → Fiber B F U
  coord : Fin w → (Fiber B F U →ₗ[k] E)
  left : ∀ r v b, coord b (cornerAction B F U r (lift v)) = i (head r) * v b
  right : ∀ s v b, coord b (action ra a m F s (lift v)) = v b * j (scal s)

variable {i : L →ₐ[k] E} {j : D →ₐ[k] E}

include t nf in
theorem layer_orbits (h : LayerModel ra a m F i j w) (n c : ℕ) :
    (layerAction i j w n c).Orbits := by
  intro x
  let v := fun (p : ℕ) (b : Fin c) (z : Fin n) (u : Fin w) ↦ x p u z b
  obtain ⟨e,o⟩ := matrix_orbits t ra a m nf (fun p b z ↦ h.lift (v p b z))
  refine ⟨e,fun p q ↦ ?_⟩
  obtain ⟨r,s,g⟩ := o p q
  refine ⟨Units.map h.head.mapMatrix.toMonoidHom r,h.scal.mapMatrix s,
    funext fun u ↦ Matrix.ext fun z b ↦ ?_⟩
  have eq := congrArg (h.coord u) (g b z)
  simp only [map_sum,h.left,h.right] at eq
  exact eq

include t nf in
theorem layer_multiplicity [Module.Finite k L] [Module.Finite k D] [Module.Finite k E]
    [Infinite k] (h : LayerModel ra a m F i j w) (p : 0 < w) : w = 1 :=
  layer_simple i j p (layer_orbits t ra a m nf h)

end Extension
end LiftingProblem.BT3.FinitePart
