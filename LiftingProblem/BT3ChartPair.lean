module
public import LiftingProblem.BT3CrossScalars

/-! # B1. The simultaneous equations for a pair of three-step charts -/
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

namespace Direct
variable [IsSepClosed k] {ra : ResidueAction C W B U} {m : Indecomposable A U.V}
    {a : X ∈ C} {b : Y ∈ C} {c : Z ∈ C} {n p q : ℕ}
namespace Chart

variable (s : Chart ra m a F n) (t : Chart ra m b G p)

theorem same (x : Square (Residue U) n) : x ∈ s.space s ↔ x ∈ s.selfMat.range :=
  ⟨fun ⟨v,e⟩ ↦ ⟨⟨v.val,v.property⟩,e⟩,fun ⟨v,e⟩ ↦ ⟨⟨v.val,v.property⟩,e⟩⟩

theorem product_radical [Module.Finite k A] (x : Matrix (Fin p) (Fin n) (Residue U))
    (hx : x ∈ s.space t) (y : Matrix (Fin n) (Fin p) (Residue U)) (hy : y ∈ t.space s)
    (f : AtomicOn B F) (g : AtomicOn B G) (ne : ¬ IsoOn B F G)
    (i j : Fin n) (u : i ≤ j) : (y*x) i j = 0 := by
  obtain ⟨r,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  have z : Seen B F G r.val := r.property
  have v : Seen B G F w.val := w.property
  let h : corner B F := ⟨_,v.comp z⟩
  have zero : headMap k _ h = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (cross_radical f g ne z v)
  have eq : s.selfMat h i j = (t.mat s w * s.mat t r) i j := by
    change s.shift.coords (fiberMap (v.comp z) U (s.shift.v j)) i = _
    rw [fiber_comp v z,Matrix.mul_apply]
    exact t.apply_mat s w _ i
  refine eq.symm.trans ((s.diagonal h i j u).trans ?_)
  rw [zero,map_zero,ite_self]

variable (s₃ : Chart ra m a F 3) (t₃ : Chart ra m b G 3)

def pairSpace (i j : Fin 2) : Submodule k (Square (Residue U) 3) :=
  ![![s₃.space s₃,t₃.space s₃],![s₃.space t₃,t₃.space t₃]] i j

theorem pair_diagram [Module.Finite k A] (tor : Torsion C) (nf : FiberNF C W B U)
    (f : AtomicOn B F) (g : AtomicOn B G) (ne : ¬ IsoOn B F G) :
    Diagram (s₃.pairSpace t₃) := by
  let M : Fin 2 → Obj k A := ![X,Y]
  let H : ∀ i, Family W (M i) := Fin.cases F (Fin.cases G (fun j ↦ Fin.elim0 j))
  have mems : ∀ i, M i ∈ C := Fin.cases a (Fin.cases b (fun j ↦ Fin.elim0 j))
  let ch : ∀ i, Chart ra m (mems i) (H i) 3 := Fin.cases s₃ (Fin.cases t₃ (fun j ↦ Fin.elim0 j))
  have dist : Distinct B H := by
    refine ⟨Fin.cases f (Fin.cases g (fun j ↦ Fin.elim0 j)),?_⟩
    intro i j e
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have y : j = 1 := by omega
      subst j
      exact ne
    · have y : j = 0 := by omega
      subst j
      rintro ⟨u,p,q⟩
      exact ne ⟨u.symm,q,p⟩
  have eq : s₃.pairSpace t₃ = fun i j ↦ (ch j).space (ch i) := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [eq]
  exact diagram ch tor nf dist


theorem three_actions [Module.Finite k A] :
    let _ := (test_field m).toField
    Bimodule s₃.selfMat.range t₃.selfMat.range (s₃.space t₃) := by
  let _ := (test_field m).toField
  exact ⟨s₃.shift.has_shift _ _,t₃.shift.has_shift _ _,
    fun _ x _ y ↦ s₃.compose t₃ t₃ y ((t₃.same _).mpr x),
    fun _ x _ y ↦ s₃.compose s₃ t₃ ((s₃.same _).mpr y) x⟩

theorem three_scalars [Module.Finite k A] [Infinite k] (tor : Torsion C) (nf : FiberNF C W B U)
    (f : AtomicOn B F) (g : AtomicOn B G) (ne : ¬ IsoOn B F G)
    (x : Square (Residue U) 3) (hx : x ∈ s₃.space t₃) (y : Residue U) :
    y • x ∈ s₃.space t₃ := by
  let _ := (test_field m).toField
  have : Infinite (Residue U) := Infinite.of_injective (algebraMap k (Residue U))
    (algebraMap k (Residue U)).injective
  exact cross_smul (s₃.pair_diagram t₃ tor nf f g ne) (s₃.three_actions t₃) (t₃.three_actions s₃)
    (fun z e w h ↦ ⟨(s₃.same _).mp (s₃.compose t₃ s₃ e h),
      (t₃.same _).mp (t₃.compose s₃ t₃ h e),s₃.product_radical t₃ z e w h f g ne⟩) hx y

end Chart
end Direct
end Extension
end LiftingProblem.BT3.FinitePart
