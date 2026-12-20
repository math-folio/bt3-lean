module

public import LiftingProblem.BT3FilterInput

/-! # I1. Restriction to an invariant subspace and descent of its action -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

variable {k A K m n l J : Type u} [Field k] [Ring A] [Algebra k A] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n] [DecidableEq l]

omit [Fintype n] [DecidableEq m] [DecidableEq n] [DecidableEq l] in
theorem left_cancel_matrix {P : Matrix n m K} (inj : Function.Injective P.mulVec)
    {G H : Matrix m l K} (e : P * G = P * H) : G = H :=
  mulVec_injective (_root_.funext fun v ↦ inj (by rw [mulVec_mulVec,e,mulVec_mulVec]))

/-- An injective intertwiner suffices to check all the algebra equations
of the smaller action. -/
def via_matrix (μ : A →ₐ[k] Matrix n n K)
    (P : Matrix n m K) (inj : Function.Injective P.mulVec)
    (ν : A → Matrix m m K) (h : ∀ a, μ a * P = P * ν a) :
    A →ₐ[k] Matrix m m K where
  toFun := ν
  map_add' a b := left_cancel_matrix inj (by
    rw [← h, _root_.map_add,Matrix.add_mul,h,h,Matrix.mul_add])
  map_mul' a b := left_cancel_matrix inj (by
    rw [← h,_root_.map_mul,Matrix.mul_assoc,h,← Matrix.mul_assoc,h,Matrix.mul_assoc])
  map_one' := left_cancel_matrix inj (by rw [← h,_root_.map_one,Matrix.one_mul,Matrix.mul_one])
  map_zero' := left_cancel_matrix inj (by rw [← h,_root_.map_zero,Matrix.zero_mul,Matrix.mul_zero])
  commutes' c := left_cancel_matrix inj (by
    rw [← h,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one])

omit [Fintype n] [DecidableEq n] in
theorem basis_matrix (S : Submodule K (n → K)) (b : Basis m K S) :
    ∃ P : Matrix n m K, Function.Injective P.mulVec ∧ Set.range P.mulVec = ↑S :=
  let P := LinearMap.toMatrix' (S.subtype.comp b.equivFun.symm.toLinearMap)
  have eq (v : m → K) : P *ᵥ v = (b.equivFun.symm v).val := LinearMap.toMatrix'_mulVec _ _
  ⟨P, fun x y e ↦ b.equivFun.symm.injective
    (Subtype.ext ((eq x).symm.trans (e.trans (eq y)))),
    Set.ext fun x ↦ ⟨fun ⟨v,hv⟩ ↦ hv ▸ eq v ▸ (b.equivFun.symm v).property,
      fun h ↦ ⟨b.equivFun ⟨x,h⟩,by rw [eq,LinearEquiv.symm_apply_apply]⟩⟩⟩


omit [Fintype n] [DecidableEq n] [DecidableEq m] in
theorem factors_matrix {P : Matrix n m K} (inj : Function.Injective P.mulVec)
    (F : Matrix n l K) (ran : Set.range F.mulVec ⊆ Set.range P.mulVec) :
    ∃ G : Matrix m l K, P * G = F :=
  let ⟨g,hg⟩ := P.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  ⟨LinearMap.toMatrix' (g.comp F.mulVecLin),mulVec_injective (_root_.funext fun v ↦
    let ⟨w,hw⟩ := ran (Set.mem_range_self v)
    by
      rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec,LinearMap.comp_apply,
        show F.mulVecLin v = P.mulVecLin w from hw.symm,
        show g (P.mulVecLin w) = w from LinearMap.congr_fun hg w]
      exact hw)⟩

theorem constant_subspace (μ : A →ₐ[k] Matrix n n K)
    (small : SmallConstant k A K (Fintype.card n))
    (S : Submodule K (n → K)) (proper : S ≠ ⊤)
    (stable : ∀ a v, v ∈ S → μ a *ᵥ v ∈ S) :
    ∃ (m : Type u) (_ : Fintype m) (_ : DecidableEq m)
      (P : Matrix n m K) (C : A → Matrix m m k), Fintype.card m < Fintype.card n ∧
      Function.Injective P.mulVec ∧ Set.range P.mulVec = ↑S ∧
      ∀ a, μ a * P = P * (C a).map (algebraMap k K) := by
  classical
  exact
    let m := Free.ChooseBasisIndex K S
    let b : Basis m K S := Free.chooseBasis K S
    let ⟨P,inj,ran⟩ := basis_matrix S b
    have lt : Fintype.card m < Fintype.card n :=
      (finrank_eq_card_basis b).ge.trans_lt ((Submodule.finrank_lt proper).trans_eq (finrank_pi K))
    have h (a : A) : ∃ G : Matrix m m K, P * G = μ a * P :=
      factors_matrix inj _ fun _ ⟨v,e⟩ ↦ ran.ge (e ▸
        (mulVec_mulVec v (μ a) P) ▸ stable a _ (ran.le (Set.mem_range_self v)))
    let ν := via_matrix μ P inj (fun a ↦ (h a).choose) (fun a ↦ (h a).choose_spec.symm)
    let ⟨Q,C,hQ,hC⟩ := small m lt ν
    have eq (v : m → K) : (P * Q) *ᵥ v = P *ᵥ Q *ᵥ v := (mulVec_mulVec v _ _).symm
    ⟨m,inferInstance,inferInstance,P * Q,C,lt,
      fun v w e ↦ mulVec_injective_iff_isUnit.mpr hQ
        (inj ((eq v).symm.trans (e.trans (eq w)))),
      Set.ext fun v ↦ ⟨fun ⟨w,e⟩ ↦ ran.le ⟨_,(eq w).symm.trans e⟩,fun hv ↦
        let ⟨w,hw⟩ := ran.ge hv
        let ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr hQ w
        ⟨x,by rw [eq,hx,hw]⟩⟩,
      fun a ↦ by rw [← Matrix.mul_assoc,
        show μ a * P = P * ν a from (h a).choose_spec.symm,Matrix.mul_assoc,hC,
        Matrix.mul_assoc]⟩

variable [Fintype J]

/-- Check a matrix intertwiner on a basis of A. -/
theorem on_basis {E : Type u} [Field E] (b : Basis J k A)
    (μ : A →ₐ[k] Matrix n n K) (x y : K →+* E)
    (same : ∀ c : k, x (algebraMap k K c) = y (algebraMap k K c))
    (F : Matrix n n E)
    (h : ∀ r, F * (μ (b r)).map y = (μ (b r)).map x * F) :
    ∀ a, F * (μ a).map y = (μ a).map x * F :=
  fun a ↦
    have sc (z : K →+* E) (r : k) (v : K) :
        z (r • v) = z (algebraMap k K r) • z v := by
      rw [Algebra.smul_def,_root_.map_mul,smul_eq_mul]
    by
      rw [← b.sum_repr a]
      simp only [_root_.map_sum,_root_.map_smul,← RingHom.mapMatrix_apply,
        _root_.map_sum,Matrix.mul_sum,Matrix.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
          Matrix.map_smulₛₗ _ (y ∘ algebraMap k K) _ (sc y _),Matrix.map_smulₛₗ _ (x ∘ algebraMap k K) _ (sc x _),
          Matrix.mul_smul,Matrix.smul_mul,h,Function.comp_apply,Function.comp_apply,same]

theorem proper_of_small (b : Basis J k A) (μ : A →ₐ[k] Matrix n n (RatFunc k))
    (small : SmallConstant k A (RatFunc (RatFunc k)) (Fintype.card n)) :
    ConstantProper (k := k) (fun r ↦ μ (b r))
      (algebraMap (RatFunc k) (RatFunc (RatFunc k))) :=
  let E := RatFunc (RatFunc k)
  let ν : A →ₐ[k] Matrix n n E :=
    (IsScalarTower.toAlgHom k (RatFunc k) E).mapMatrix.comp μ
  fun S proper stable ↦
    have hs (a : A) (v : n → E) (hv : v ∈ S) : ν a *ᵥ v ∈ S :=
      (b.sum_repr a) ▸ (show ν (∑ i, b.repr a i • b i) *ᵥ v ∈ S from by
        rw [_root_.map_sum,Matrix.sum_mulVec]
        exact S.sum_mem fun i _ ↦ by rw [_root_.map_smul,Matrix.smul_mulVec]
                                     exact S.smul_of_tower_mem _ (stable i _ hv))
    let ⟨m,fm,dm,P,C,lt,inj,ran,e⟩ := constant_subspace ν small S proper hs
    ⟨m,fm,dm,P,fun r ↦ C (b r),lt,inj,ran,fun r ↦
      (e (b r)).trans (congrArg (P * ·) (Matrix.ext fun _ _ ↦
        IsScalarTower.algebraMap_apply k (RatFunc k) E _))⟩

end LiftingProblem.BT3.Block
