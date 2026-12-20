module
public import LiftingProblem.BT3TestOrder

/-! # A5. One subspace over the residue division algebra -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension
variable {B : Set (Obj k A)} {F : Family W X} {G : Family W Y} {u : X.V →ₗ[A] Y.V}

def AtomicOn (B : Set (Obj k A)) (F : Family W X) : Prop :=
  Nontrivial X.V ∧ ∀ v : Module.End A X.V, Seen B F F v → v.comp v = v →
    v = 0 ∨ v = LinearMap.id

def IsoOn (B : Set (Obj k A)) (F : Family W X) (G : Family W Y) : Prop :=
  ∃ e : X.V ≃ₗ[A] Y.V, Seen B F G e.toLinearMap ∧ Seen B G F e.symm.toLinearMap

def FiniteOn (C W B : Set (Obj k A)) : Prop :=
  ∀ (X : ℕ → Obj k A), (∀ i, X i ∈ C) → ∀ H : ∀ i, Family W (X i),
    (∀ i, AtomicOn B (H i)) → ∃ i j, i ≠ j ∧ IsoOn B (H i) (H j)

def Arrow (L : ChoiceAt B F U) (M : ChoiceAt B G U) (u : X.V →ₗ[A] Y.V) :=
  Seen B F G u ∧ ∀ c ∈ L.L, Obj.push U X Y u c ∈ M.L

def PointIso (L : ChoiceAt B F U) (M : ChoiceAt B G U) :=
  ∃ e : X.V ≃ₗ[A] Y.V, Arrow L M e.toLinearMap ∧ Arrow M L e.symm.toLinearMap

def PointAtomic (L : ChoiceAt B F U) : Prop :=
  Nontrivial X.V ∧ ∀ v : Module.End A X.V, Arrow L L v → v.comp v = v →
    v = 0 ∨ v = LinearMap.id

def PointNF (C W B : Set (Obj k A)) (U : Obj k A) : Prop :=
  ∀ X ∈ C, ∀ F : Family W X, ∀ L : ℕ → ChoiceAt B F U,
    ∃ i j, i ≠ j ∧ PointIso (L i) (L j)

def PointFinite (C W B : Set (Obj k A)) (U : Obj k A) : Prop :=
  ∀ (X : ℕ → Obj k A), (∀ i, X i ∈ C) → ∀ (F : ∀ i, Family W (X i))
    (L : ∀ i, ChoiceAt B (F i) U),
    (∀ i, PointAtomic (L i)) → ∃ i j, i ≠ j ∧ PointIso (L i) (L j)

def ResidueAction (C W B : Set (Obj k A)) (U : Obj k A) : Prop :=
  ∀ X ∈ C, ∀ F : Family W X, ∀ p : Module.End A U.V, ¬ IsUnit p →
    ∀ c ∈ allowed B F U, Obj.pull U U X p c ∈ forced B F U

/-- Specialized form of ST still required. Each L is a subspace of
allowed / forced over the residue division algebra, written as its inverse image. -/
def OnePointStep (k : Type u) [Field k] : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
    ∀ C W B : Set (Obj k A), Torsion C → Wide W → B ⊆ W →
    ∀ U ∈ W, Indecomposable A U.V → ResidueAction C W B U →
      FiniteOn C W B → PointNF C W B U → PointFinite C W B U

theorem arrow_of_extension (l : B ⊆ W) (m : U ∈ W) {L : ChoiceAt B F U} {M : ChoiceAt B G U}
    (a : Preserves (L.extend l m) (M.extend l m) u) : Arrow L M u := by
  constructor
  · intro T t c d
    rw [← M.old l m t]
    exact a T (l t) c (by rw [L.old l m t]; exact d)
  · intro c d
    rw [← M.new l m]
    exact a U m c (by rw [L.new l m]; exact d)

theorem point_nf (l : B ⊆ W) (m : U ∈ W) (nf : NF C W) : PointNF C W B U := by
  intro X x F L
  obtain ⟨i,j,n,e,f,g⟩ := nf X x (fun i ↦ (L i).extend l m)
  exact ⟨i,j,n,e,arrow_of_extension l m f,arrow_of_extension l m g⟩

theorem insert_seen (l : B ⊆ W) (m : U ∈ W) :
    Seen (insert U B) F G u ↔ Arrow (actual F l m) (actual G l m) u := by
  exact ⟨fun h ↦ ⟨fun T t ↦ h T (Set.mem_insert_of_mem _ t),h U (Set.mem_insert _ _)⟩,
    fun h T t ↦ by rcases t with rfl | b; exact h.2; exact h.1 T b⟩

theorem insert_finite (l : B ⊆ W) (m : U ∈ W) (h : PointFinite C W B U) :
    FiniteOn C W (insert U B) := by
  intro X a H d
  obtain ⟨i,j,n,e,f,g⟩ := h X a H (fun i ↦ actual (H i) l m)
    (fun i ↦ ⟨(d i).1,fun v t ↦ (d i).2 v ((insert_seen l m).mpr t)⟩)
  exact ⟨i,j,n,e,(insert_seen l m).mpr f,(insert_seen l m).mpr g⟩

end Extension
end LiftingProblem.BT3.FinitePart
