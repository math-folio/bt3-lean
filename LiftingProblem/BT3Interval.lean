module
public import LiftingProblem.BT3Subfunctor

/-! # A5. The interval of values at one test object -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

def Seen (B : Set (Obj k A)) (F : Family W X) (G : Family W Y) (u : X.V →ₗ[A] Y.V) :=
  ∀ T ∈ B, ∀ c ∈ F.spaces T, Obj.push T X Y u c ∈ G.spaces T

def pullMap (X : Obj k A) (p : U.V →ₗ[A] T.V) : Cycle T X →ₗ[k] Cycle U X :=
  { toFun := Obj.pull T U X p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

def pushMap (T : Obj k A) (u : X.V →ₗ[A] Y.V) : Cycle T X →ₗ[k] Cycle T Y where
  toFun := Obj.push T X Y u
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ map_add u _ _)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦
    LinearMap.map_smul_of_tower u _ _)

def allowed (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) : Submodule k (Cycle U X) :=
  ⨅ T ∈ B, ⨅ p : T.V →ₗ[A] U.V,
    (F.spaces T).comap (pullMap (U := T) (T := U) X p)

def forced (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) : Submodule k (Cycle U X) :=
  coboundaries U X ⊔ ⨆ T ∈ B, ⨆ p : U.V →ₗ[A] T.V,
    (F.spaces T).map (pullMap (U := U) (T := T) X p)

theorem mem_allowed {c : Cycle U X} :
    c ∈ allowed B F U ↔ ∀ T ∈ B, ∀ p : T.V →ₗ[A] U.V, Obj.pull U T X p c ∈ F.spaces T := by
  simp only [allowed,Submodule.mem_iInf,Submodule.mem_comap]
  rfl

theorem forced_le {L : Submodule k (Cycle U X)} :
    forced B F U ≤ L ↔ coboundaries U X ≤ L ∧
      ∀ T ∈ B, ∀ p : U.V →ₗ[A] T.V, ∀ c ∈ F.spaces T, Obj.pull T U X p c ∈ L := by
  simp only [forced,sup_le_iff,iSup_le_iff,Submodule.map_le_iff_le_comap]
  exact and_congr_right fun _ ↦ ⟨fun l T t p _ m ↦ l T t p m,fun l T t p _ m ↦ l T t p _ m⟩

structure ChoiceAt (B : Set (Obj k A)) (F : Family W X) (U : Obj k A) where
  L : Submodule k (Cycle U X)
  lo : forced B F U ≤ L
  hi : L ≤ allowed B F U
  stable : ∀ p : Module.End A U.V, ∀ c ∈ L, Obj.pull U U X p c ∈ L

def actual (F : Family W X) (l : B ⊆ W) (m : U ∈ W) : ChoiceAt B F U where
  L := F.spaces U
  lo := forced_le.mpr ⟨F.lower U m,fun _ t p ↦ F.pull m (l t) p⟩
  hi := fun _ a ↦ mem_allowed.mpr fun _ t p ↦ F.pull (l t) m p _ a
  stable := F.pull m m

theorem Seen.upper (h : Seen B F G u) (U : Obj k A) :
    allowed B F U ≤ (allowed B G U).comap (pushMap (X := X) (Y := Y) U u) :=
  fun _ a ↦ mem_allowed.mpr fun T t p ↦ h T t _ (mem_allowed.mp a T t p)

theorem Seen.lower (h : Seen B F G u) (U : Obj k A) :
    forced B F U ≤ (forced B G U).comap (pushMap (X := X) (Y := Y) U u) := by
  apply forced_le.mpr
  have lb := forced_le.mp (le_refl (forced B G U))
  refine ⟨fun c a ↦ lb.1 ?_,fun T t p c a ↦ lb.2 T t p _ (h T t c a)⟩
  exact preserves_of_map (W := Set.univ) (i := LinearMap.id) (j := LinearMap.id) (u := u)
    (X := X) (Y := Y) (Z := X) (V := Y) u rfl U trivial _ a

variable (L : ChoiceAt B F U)

def ChoiceAt.extend (l : B ⊆ W) (m : U ∈ W) : Family W X where
  spaces T := allowed B F T ⊓ ⨅ p : U.V →ₗ[A] T.V,
    L.L.comap (pullMap (U := U) (T := T) X p)
  lower := by
    intro T t c a
    refine ⟨mem_allowed.mpr fun R r p ↦ F.pull (l r) t p c (F.lower T t a),
      (Submodule.mem_iInf _).mpr fun p ↦ ?_⟩
    exact (forced_le.mp L.lo).1 ((image W (X := X) (Z := X) LinearMap.id).pull m t p _ a)
  pull := by
    rintro R T _ _ p c ⟨a,b⟩
    exact ⟨mem_allowed.mpr fun Z z q ↦ mem_allowed.mp a _ z (p.comp q),
      (Submodule.mem_iInf _).mpr fun q ↦ (Submodule.mem_iInf _).mp b (p.comp q)⟩

theorem ChoiceAt.old (l : B ⊆ W) (m : U ∈ W) (t : T ∈ B) :
    (L.extend l m).spaces T = F.spaces T := by
  apply le_antisymm
  · exact fun _ a ↦ mem_allowed.mp a.1 T t LinearMap.id
  · exact fun c a ↦ ⟨mem_allowed.mpr fun _ r p ↦ F.pull (l r) (l t) p _ a,
      (Submodule.mem_iInf _).mpr fun p ↦ (forced_le.mp L.lo).2 T t p c a⟩

theorem ChoiceAt.new (l : B ⊆ W) (m : U ∈ W) :
    (L.extend l m).spaces U = L.L := by
  apply le_antisymm
  · exact fun _ a ↦ (Submodule.mem_iInf _).mp a.2 (LinearMap.id : Module.End A U.V)
  · exact fun c a ↦ ⟨L.hi a,(Submodule.mem_iInf _).mpr fun p ↦ L.stable p c a⟩

end Extension
end LiftingProblem.BT3.FinitePart
