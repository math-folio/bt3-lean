module
public import LiftingProblem.BT3EndSeen

/-! # B. The subspace on which the residue field acts -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

instance allowedGroup (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) :
    AddCommGroup ↥(allowed B F U) :=
  @Submodule.addCommGroup k ↥(Cycle U X) _ _ _ (allowed B F U)

def floorSpace (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) :
    Submodule k (allowed B F U) :=
  (forced B F U).comap (allowed B F U).subtype

abbrev Fiber (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) :=
  (↥(allowed B F U)) ⧸ floorSpace B F U

theorem allowed_pull (p : Module.End A U.V) {c : Cycle U X} (a : c ∈ allowed B F U) :
    Obj.pull U U X p c ∈ allowed B F U :=
  mem_allowed.mpr fun T t q ↦ mem_allowed.mp a T t (p.comp q)

theorem forced_pull (p : Module.End A U.V) :
    forced B F U ≤ (forced B F U).comap (pullMap (U := U) (T := U) X p) := by
  have a := forced_le.mp (le_refl (forced B F U))
  apply forced_le.mpr
  exact ⟨fun _ m ↦ a.1 ((image Set.univ (X := X) (Z := X) LinearMap.id).pull
      (U := U) (T := U) trivial trivial p _ m),
    fun T t q c m ↦ a.2 T t (q.comp p) c m⟩

def pre (p : Module.End A U.V) (c : allowed B F U) : allowed B F U :=
  ⟨Obj.pull U U X p c.val,allowed_pull p c.property⟩

def rightOp (B : Set (Obj k A)) (F : Family W X) (U : Obj k A)
    (p : Module.End A U.V) : Module.End k (Fiber B F U) :=
  (floorSpace B F U).mapQ (floorSpace B F U)
    ((pullMap (U := U) (T := U) X p).restrict (fun _ a ↦ allowed_pull p a))
      (fun x a ↦ forced_pull (B := B) (F := F) p (show x.val ∈ forced B F U from a))

theorem right_mk (p : Module.End A U.V) (c : allowed B F U) :
    rightOp B F U p (Submodule.Quotient.mk c) = Submodule.Quotient.mk (pre p c) := rfl

def fiberMap (h : Seen B F G u) (U : Obj k A) : Fiber B F U →ₗ[k] Fiber B G U :=
  (floorSpace B F U).mapQ (floorSpace B G U)
    ((pushMap (X := X) (Y := Y) U u).restrict (fun _ a ↦ h.upper U a))
      (fun x a ↦ h.lower U (show x.val ∈ forced B F U from a))

theorem fiber_commute (h : Seen B F G u) (p : Module.End A U.V) (x : Fiber B F U) :
    fiberMap h U (rightOp B F U p x) = rightOp B G U p (fiberMap h U x) := by
  obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
  rfl

theorem right_radical (ra : ResidueAction C W B U) (a : X ∈ C) (n : Nontrivial U.V)
    {p : Module.End A U.V} (m : p ∈ Ring.jacobson (Module.End A U.V)) :
    rightOp B F U p = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
  exact (Submodule.Quotient.mk_eq_zero (floorSpace B F U)).mpr
    (ra X a F p (nonunit_of_radical U n m) _ c.property)

def rightLinear (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) :
    Module.End A U.V →ₗ[k] Module.End k (Fiber B F U) where
  toFun := rightOp B F U
  map_add' p q := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    have e : pre (p+q) c = pre p c + pre q c :=
      Subtype.ext (Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun z ↦
        map_add (c.val.val a) (p z) (q z)))
    exact (congrArg (floorSpace B F U).mkQ e).trans (map_add _ _ _)
  map_smul' t p := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    have e : pre (t • p) c = t • pre p c :=
      Subtype.ext (Subtype.ext (LinearMap.ext fun a ↦ LinearMap.ext fun z ↦
        map_smul (c.val.val a) t (p z)))
    exact (congrArg (floorSpace B F U).mkQ e).trans (map_smul _ _ _)

abbrev Residue (U : Obj k A) := Module.End A U.V ⧸ Ring.jacobson (Module.End A U.V)

def action [IsSepClosed k] (ra : ResidueAction C W B U) (a : X ∈ C)
    (m : Indecomposable A U.V) (F : Family W X) :
    Residue U →ₐ[k] Module.End k (Fiber B F U) := by
  let l := rightLinear B F U
  have one : l 1 = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    rfl
  have mul (p q : Module.End A U.V) : l (p*q) = l p * l q := by
    have z : p*q - q*p ∈ Ring.jacobson (Module.End A U.V) := Ideal.Quotient.eq.mp
      (by rw [map_mul,map_mul]; exact (test_field m).mul_comm _ _)
    have e : l (p*q - q*p) = 0 := right_radical ra a m.1 z
    rw [map_sub,sub_eq_zero] at e
    rw [e]
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨c,rfl⟩ := (floorSpace B F U).mkQ_surjective x
    rfl
  exact Ideal.Quotient.liftₐ _ (AlgHom.ofLinearMap l one mul)
    (fun _ t ↦ right_radical ra a m.1 t)

end Extension
end LiftingProblem.BT3.FinitePart
