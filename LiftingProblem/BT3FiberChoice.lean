module
public import LiftingProblem.BT3Fiber

/-! # B. The interval and the subspaces of its quotient -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

structure Piece (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) where
  carrier : Submodule k (Fiber B F U)
  stable : ∀ p : Module.End A U.V, ∀ x ∈ carrier, rightOp B F U p x ∈ carrier

def ChoiceAt.piece (L : ChoiceAt B F U) : Piece B F U where
  carrier := (L.L.comap (allowed B F U).subtype).map (floorSpace B F U).mkQ
  stable := by
    rintro p _ ⟨c,m,rfl⟩
    exact ⟨pre p c,L.stable p _ m,rfl⟩

theorem ChoiceAt.mem (L : ChoiceAt B F U) (c : allowed B F U) :
    (floorSpace B F U).mkQ c ∈ L.piece.carrier ↔ c.val ∈ L.L := by
  refine ⟨?_,fun t ↦ ⟨c,t,rfl⟩⟩
  rintro ⟨d,hd,e⟩
  have t : d.val - c.val ∈ forced B F U := (Submodule.Quotient.eq _).mp e
  have v := Submodule.sub_mem (R := k) (M := ↥(Cycle U X)) L.L (show d.val ∈ L.L from hd) (L.lo t)
  exact (congrArg (fun x ↦ x ∈ L.L) (sub_sub_cancel d.val c.val)).mp v

def Piece.choice (L : Piece B F U) (l : B ⊆ W) (m : U ∈ W) : ChoiceAt B F U where
  L := (L.carrier.comap (floorSpace B F U).mkQ).map (allowed B F U).subtype
  lo := by
    intro c a
    let d : allowed B F U := ⟨c,(actual F l m).hi ((actual F l m).lo a)⟩
    refine ⟨d,?_,rfl⟩
    have e : (floorSpace B F U).mkQ d = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (show d ∈ floorSpace B F U from a)
    exact (show (floorSpace B F U).mkQ d ∈ L.carrier by rw [e]; exact L.carrier.zero_mem)
  hi := by rintro _ ⟨d,_,rfl⟩; exact d.property
  stable := by
    rintro p _ ⟨d,a,rfl⟩
    exact ⟨pre p d,L.stable p _ a,rfl⟩

theorem Piece.recover (L : Piece B F U) (l : B ⊆ W) (m : U ∈ W) :
    (L.choice l m).piece.carrier = L.carrier := by
  ext x
  obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
  rw [ChoiceAt.mem]
  refine ⟨?_,fun a ↦ ⟨c,a,rfl⟩⟩
  rintro ⟨d,t,e⟩
  exact (show d = c from Subtype.ext e) ▸
    (show (floorSpace B F U).mkQ d ∈ L.carrier from t)

theorem Piece.scalars [IsSepClosed k] (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (L : Piece B F U) (r : Residue U) :
    ∀ x ∈ L.carrier, action ra a m F r x ∈ L.carrier := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact L.stable p

theorem arrow_iff {L : ChoiceAt B F U} {M : ChoiceAt B G U} :
    Arrow L M u ↔ ∃ h : Seen B F G u, ∀ x ∈ L.piece.carrier, fiberMap h U x ∈ M.piece.carrier := by
  constructor
  · rintro ⟨h,m⟩
    refine ⟨h,?_⟩
    rintro _ ⟨d,t,rfl⟩
    exact ⟨⟨_,h.upper U d.property⟩,m _ t,rfl⟩
  · rintro ⟨h,m⟩
    refine ⟨h,fun c a ↦ ?_⟩
    let d : allowed B F U := ⟨c,L.hi a⟩
    let e : allowed B G U := ⟨_,h.upper U d.property⟩
    exact (M.mem e).mp (m _ ((L.mem d).mpr a))

end Extension
end LiftingProblem.BT3.FinitePart
