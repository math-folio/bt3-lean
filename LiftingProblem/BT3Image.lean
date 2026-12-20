module

public import LiftingProblem.BT3GenericCriterion
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! # I1. Detect the image of a mixed map without extending the radical

Apply coefficient functionals independently for the two embeddings.
No specialization of a determinant and no assumption of a perfect field.
-/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Matrix Module
universe u
variable {n m l J K E : Type u} [Field K] [Field E] [Fintype m] [Fintype n]

theorem small_product [DecidableEq n] (h : Fintype.card m < Fintype.card n)
    (P : Matrix n m K) (Q : Matrix m n K) : ¬ IsUnit (P * Q) :=
  fun hu ↦
    let ⟨B,hB⟩ := hu.exists_right_inv
    have e : (1 : Matrix n n K).rank ≤ Fintype.card m :=
      hB ▸ (rank_mul_le_left (P * Q) B).trans
        ((rank_mul_le_left P Q).trans (rank_le_card_width P))
    h.not_ge (rank_one.symm.le.trans e)

section
variable [Algebra K E]

omit [Fintype n] in
theorem coeff_left (P : Matrix l m K) (Q : Matrix m n E) (f : Dual K E) :
    (P.map (algebraMap K E) * Q).map f = P * Q.map f :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,← Algebra.smul_def,map_smul,
      smul_eq_mul]

omit [Fintype n] in
theorem coeff_right (P : Matrix l m E) (Q : Matrix m n K) (f : Dual K E) :
    (P * Q.map (algebraMap K E)).map f = P.map f * Q :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

end

def Coeff (x : K →+* E) (f : E → K) : Prop :=
  (∀ a b, f (a+b) = f a + f b) ∧ (∀ c z, f (x c * z) = c * f z)

theorem separate_coeff (x : K →+* E) (z : E)
    (h : ∀ f : E → K, Coeff x f → f z = 0) : z = 0 :=
  letI := x.toAlgebra
  (Module.forall_dual_apply_eq_zero_iff K z).mp fun f ↦
    h f ⟨map_add f,fun c w ↦ map_smul f c w⟩

theorem coefficient (x : K →+* E) (f : E → K) (hf : Coeff x f)
    (M : Matrix n n K) (C : Matrix m m K) (P : Matrix n m E)
    (h : M.map x * P = P * C.map x) : M * P.map f = P.map f * C :=
  letI := x.toAlgebra
  let g : Dual K E := { toFun := f, map_add' := hf.1, map_smul' := hf.2 }
  (coeff_left M P g).symm.trans ((congrArg (fun T ↦ Matrix.map T f) h).trans
    (coeff_right P C g))

omit [Fintype n] in
theorem coefficient_zero (x : K →+* E) (P : Matrix n m K) (Q : Matrix m n E)
    (i j : n) (h : ∀ f : E → K, Coeff x f → (P * Q.map f) i j = 0) :
    (P.map x * Q) i j = 0 :=
  letI := x.toAlgebra
  (Module.forall_dual_apply_eq_zero_iff K _).mp fun f ↦
    (congrArg (fun T : Matrix n n K ↦ T i j) (coeff_left P Q f)).trans
      (h f ⟨map_add f,fun c w ↦ map_smul f c w⟩)

theorem mixed_image [DecidableEq m] [DecidableEq n] {lev : n → ℕ}
    {M : J → Matrix n n K} (loc : LocalRows lev M)
    (x y : K →+* E) (C : J → Matrix m m K)
    (lt : Fintype.card m < Fintype.card n) (P : Matrix n m E) (Q : Matrix m n E)
    (hp : ∀ a, (M a).map x * P = P * (C a).map x)
    (hq : ∀ a, Q * (M a).map y = (C a).map y * Q)
    (sur : ∃ B : Matrix n m E, Q * B = 1) :
    EmptyRows lev (P * Q) := by
  obtain ⟨B,hB⟩ := sur
  intro i hi j
  refine Finset.sum_eq_zero fun l _ ↦ mul_eq_zero_of_left (separate_coeff x (P i l) ?_) _
  intro f hf
  have eq (a : J) := coefficient x f hf (M a) (C a) P (hp a)
  have row (r : n) : ((P.map f).map y * Q) i r = 0 := by
    refine coefficient_zero y _ Q i r fun g hg ↦ ?_
    have eg (a : J) := coefficient y g hg (C a) (M a) Q (hq a).symm
    have comm : ∀ a, (P.map f * Q.map g) * M a = M a * (P.map f * Q.map g) :=
      fun a ↦ by rw [Matrix.mul_assoc,← eg,← Matrix.mul_assoc,← eq,Matrix.mul_assoc]
    exact (loc _ comm).2 (small_product lt _ _) i hi r
  have ez : ((P.map f).map y * Q * B) i l = 0 :=
    Finset.sum_eq_zero fun r _ ↦ mul_eq_zero_of_left (row r) _
  rw [Matrix.mul_assoc,hB,Matrix.mul_one,Matrix.map_apply,Matrix.map_apply] at ez
  exact y.injective (ez.trans (map_zero y).symm)

theorem factor_image [DecidableEq m] [DecidableEq n]
    (F : Matrix n n E) (P : Matrix n m E) (inj : Function.Injective P.mulVec)
    (ran : Set.range P.mulVec = Set.range F.mulVec) :
    ∃ Q : Matrix m n E, P * Q = F ∧ ∃ B : Matrix n m E, Q * B = 1 := by
  obtain ⟨g,hg⟩ := P.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let Q := LinearMap.toMatrix' (g.comp F.mulVecLin)
  have eq (v : n → E) : P *ᵥ (Q *ᵥ v) = F *ᵥ v := by
    obtain ⟨w,hw⟩ := ran.ge (Set.mem_range_self (f := F.mulVec) v)
    rw [LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,
      show F.mulVecLin v = P.mulVecLin w from hw.symm,
      show g (P.mulVecLin w) = w from LinearMap.congr_fun hg w]
    exact hw
  have sur : Function.Surjective Q.mulVec := fun w ↦
    let ⟨v,hv⟩ := ran.le (Set.mem_range_self (f := P.mulVec) w)
    ⟨v,inj ((eq v).trans hv)⟩
  obtain ⟨b,hb⟩ := Q.mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr sur)
  exact ⟨Q,mulVec_injective (_root_.funext fun v ↦ (mulVec_mulVec v P Q).symm.trans (eq v)),
    LinearMap.toMatrix' b, mulVec_injective (_root_.funext fun w ↦ by
      rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec b,one_mulVec]
      exact LinearMap.congr_fun hb w)⟩

/-- Every proper invariant subspace has a basis in which the generators
act by constant matrices. We state it on the x-copy over k(x,y). -/
def ConstantProper {k : Type u} [Field k] [Algebra k K] (M : J → Matrix n n K)
    (x : K →+* E) : Prop :=
  ∀ S : Submodule E (n → E), S ≠ ⊤ →
    (∀ a v, v ∈ S → (M a).map x *ᵥ v ∈ S) →
    ∃ (m : Type u) (_ : Fintype m) (_ : DecidableEq m) (P : Matrix n m E)
      (C : J → Matrix m m k), Fintype.card m < Fintype.card n ∧
      Function.Injective P.mulVec ∧ Set.range P.mulVec = ↑S ∧
      ∀ a, (M a).map x * P = P * ((C a).map (algebraMap k K)).map x

variable {k : Type u} [Field k] [DecidableEq n]

theorem mixed_of_moving [Algebra k K] (x y : K →+* E)
    (same : ∀ c : k, x (algebraMap k K c) = y (algebraMap k K c))
    {M : J → Matrix n n K} {lev : n → ℕ} (loc : LocalRows lev M)
    (smaller : ConstantProper (k := k) M x) (F : Matrix n n E)
    (hom : ∀ a, F * (M a).map y = (M a).map x * F)
    (moving : ¬ IsUnit F) : EmptyRows lev F := by
  have small : F.mulVecLin.range ≠ ⊤ := fun h ↦
    moving (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp h))
  have stable (a : J) (v : n → E) (hv : v ∈ F.mulVecLin.range) :
      (M a).map x *ᵥ v ∈ F.mulVecLin.range := by
    obtain ⟨w,rfl⟩ := hv
    exact ⟨(M a).map y *ᵥ w, by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,hom,
      mulVec_mulVec]⟩
  obtain ⟨m,fm,dm,P,D,lt,inj,ran,hp⟩ := smaller _ small stable
  obtain ⟨Q,he,sur⟩ := factor_image F P inj ran
  let C := fun a ↦ (D a).map (algebraMap k K)
  have heq (a : J) : (C a).map x = (C a).map y := Matrix.ext fun _ _ ↦ same _
  have hq (a : J) : Q * (M a).map y = (C a).map y * Q := by
    have hh : P * (Q * (M a).map y) = P * ((C a).map y * Q) := by
      rw [← heq,← Matrix.mul_assoc,he,hom,← Matrix.mul_assoc,← hp a,Matrix.mul_assoc,he]
    exact mulVec_injective (_root_.funext fun v ↦ inj (by rw [mulVec_mulVec,hh,mulVec_mulVec]))
  exact he ▸ mixed_image loc x y C lt P Q hp hq sur

theorem same_constants (c : k) :
    algebraMap (RatFunc k) (RatFunc (RatFunc k)) (algebraMap k (RatFunc k) c) =
      second k (RatFunc k) (algebraMap k (RatFunc k) c) := by
  have h := (second_eval (S := RatFunc k) (Polynomial.C c)).symm
  rw [Polynomial.aeval_C,Polynomial.map_C,RatFunc.algebraMap_C] at h
  exact h

/-- Finite input after choosing the bases in I1. Neither a statement
about mixed images nor a hypothesis on infinite modules is needed. -/
structure Moving (k A n J : Type u) [Field k] [Ring A] [Algebra k A]
    [Fintype n] [DecidableEq n] where
  b : Basis J k A
  μ : A →ₐ[k] Matrix n n (RatFunc k)
  lev : n → ℕ
  proper : ∃ i, lev i = 0
  fixed : ∀ r i j, lev j ≠ 0 → ∃ c : k, μ (b r) i j = algebraMap k (RatFunc k) c
  control : LocalRows lev (fun r ↦ μ (b r))
  lowers : ∀ F : Matrix n n (RatFunc k), (∀ i j, lev i = 0 → F i j = 0) →
    (∀ r, F * μ (b r) = μ (b r) * F) → ∀ i j, forbidden lev i j → F i j = 0
  smaller : ConstantProper (k := k) (fun r ↦ μ (b r))
    (algebraMap (RatFunc k) (RatFunc (RatFunc k)))
  moves : ∀ F : Matrix n n (RatFunc (RatFunc k)),
    (∀ r, F * (μ (b r)).map (second k (RatFunc k)) =
      (μ (b r)).map (algebraMap (RatFunc k) (RatFunc (RatFunc k))) * F) →
    ¬ IsUnit F

variable {A : Type u} [Ring A] [Algebra k A]

def Moving.generic (D : Moving k A n J) : Generic k A n J :=
  ⟨D.b,D.μ,D.lev,D.proper,D.fixed,D.control,fun F h i j hi ↦
    mixed_of_moving _ _ same_constants D.control D.smaller F h (D.moves F h) i hi j,D.lowers⟩

theorem Moving.maximum [Fintype J] [Module.Finite k A] (D : Moving k A n J)
    (ι : Type u) [Infinite ι] : Triple.Maximum k A ι :=
  D.generic.maximum ι

end LiftingProblem.BT3.Block
