module

public import LiftingProblem.BT3FilterSubspace
public import LiftingProblem.BT3FilterBasis

/-! # I1. Minimality excludes a nontrivial Fitting decomposition -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix Module
universe u

variable {k A K m n l J : Type u} [Field k] [Ring A] [Algebra k A] [Field K] [Algebra k K]
    [Fintype m] [Fintype n] [Fintype l] [DecidableEq m] [DecidableEq n] [DecidableEq l]

def columns (P : Matrix n m K) (Q : Matrix n l K) : Matrix n (m ⊕ l) K :=
  Matrix.of fun i ↦ Sum.elim (P i) (Q i)

omit [DecidableEq m] [DecidableEq n] [DecidableEq l] [Fintype n] in
theorem columns_vec (P : Matrix n m K) (Q : Matrix n l K) (v : m ⊕ l → K) :
    columns P Q *ᵥ v = P *ᵥ (v ∘ Sum.inl) + Q *ᵥ (v ∘ Sum.inr) :=
  _root_.funext fun _ ↦ Fintype.sum_sum_type _

omit [DecidableEq m] [DecidableEq n] [DecidableEq l] [Fintype n] in
theorem columns_bij {U V : Submodule K (n → K)} (compl : IsCompl U V)
    (P : Matrix n m K) (Q : Matrix n l K) (inj : Function.Injective P.mulVec)
    (ran : Set.range P.mulVec = ↑U) (inj' : Function.Injective Q.mulVec)
    (ran' : Set.range Q.mulVec = ↑V) : Function.Bijective (columns P Q).mulVec :=
  ⟨(LinearMap.ker_eq_bot (f := (columns P Q).mulVecLin)).mp
    (LinearMap.ker_eq_bot'.mpr fun v h ↦
      have e := add_eq_zero_iff_eq_neg.mp ((columns_vec _ _ v).symm.trans h)
      have p : P *ᵥ (v ∘ Sum.inl) = 0 := Submodule.disjoint_def'.mp compl.disjoint _
        (ran.le (Set.mem_range_self _)) _ (V.neg_mem (ran'.le (Set.mem_range_self _))) e
      have q : Q *ᵥ (v ∘ Sum.inr) = 0 := neg_eq_zero.mp (e.symm.trans p)
      _root_.funext (Sum.rec (fun i ↦ congrFun (inj (p.trans (mulVec_zero _).symm)) i)
        (fun i ↦ congrFun (inj' (q.trans (mulVec_zero _).symm)) i))),
    fun v ↦
      let ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp (compl.sup_eq_top.ge (Submodule.mem_top (x := v)))
      let ⟨a,ha⟩ := ran.ge hx
      let ⟨b,hb⟩ := ran'.ge hy
      ⟨Sum.elim a b,by rw [columns_vec]; exact (congrArg₂ (· + ·) ha hb).trans e⟩⟩

theorem matrix_inverse {P : Matrix n m K} (h : Function.Bijective P.mulVec) :
    ∃ T : Matrix m n K, P * T = 1 ∧ T * P = 1 :=
  let e := LinearEquiv.ofBijective P.mulVecLin h
  have eq : LinearMap.toMatrix' e.toLinearMap = P :=
    mulVec_injective (_root_.funext fun _ ↦ LinearMap.toMatrix'_mulVec _ _)
  ⟨LinearMap.toMatrix' e.symm.toLinearMap,
    (congrArg (· * _) eq.symm).trans (inverse_matrices e),
    (congrArg (_ * ·) eq.symm).trans (inverse_matrices e.symm)⟩


omit [DecidableEq m] [DecidableEq n] [DecidableEq l] in
theorem columns_constant (P : Matrix n m K) (Q : Matrix n l K)
    (B : Matrix n n K) (C : Matrix m m k) (D : Matrix l l k)
    (hP : B * P = P * C.map (algebraMap k K))
    (hQ : B * Q = Q * D.map (algebraMap k K)) :
    B * columns P Q = columns P Q * (fromBlocks C 0 0 D).map (algebraMap k K) :=
  Matrix.ext fun i ↦ Sum.rec
    (fun j ↦ by
      simp only [Matrix.mul_apply,Fintype.sum_sum_type,columns,Matrix.of_apply,Sum.elim_inl,
        Sum.elim_inr,Matrix.map_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.zero_apply,
        _root_.map_zero,mul_zero,Finset.sum_const_zero,add_zero]
      exact congrArg (fun T : Matrix n m K ↦ T i j) hP)
    (fun j ↦ by
      simp only [Matrix.mul_apply,Fintype.sum_sum_type,columns,Matrix.of_apply,Sum.elim_inl,
        Sum.elim_inr,Matrix.map_apply,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.zero_apply,
        _root_.map_zero,mul_zero,Finset.sum_const_zero,zero_add]
      exact congrArg (fun T : Matrix n l K ↦ T i j) hQ)

def Apart (μ : A →ₐ[k] Matrix n n (RatFunc k)) : Prop :=
  ∀ F : Matrix n n (RatFunc (RatFunc k)),
    (∀ a, F * (μ a).map (second k (RatFunc k)) =
      (μ a).map (algebraMap (RatFunc k) (RatFunc (RatFunc k))) * F) → ¬ IsUnit F

omit [DecidableEq n] [DecidableEq m] in
theorem map_identity {E : Type u} [Field E] (x : K →+* E)
    (M : Matrix n n K) (P : Matrix n m K) (C : Matrix m m K)
    (h : M * P = P * C) :
    M.map x * P.map x = P.map x * C.map x := by
  rw [← Matrix.map_mul,h,Matrix.map_mul]

omit [DecidableEq m] in
theorem not_apart_of_constant (μ : A →ₐ[k] Matrix n n (RatFunc k))
    (P : Matrix n m (RatFunc k)) (bij : Function.Bijective P.mulVec)
    (C : A → Matrix m m k)
    (h : ∀ a, μ a * P = P * (C a).map (algebraMap k (RatFunc k))) : ¬ Apart μ := by
  classical
  exact
    let ⟨T,hT,hT'⟩ := matrix_inverse bij
    let x := algebraMap (RatFunc k) (RatFunc (RatFunc k))
    let y := second k (RatFunc k)
    let D := fun a ↦ (C a).map (algebraMap k (RatFunc k))
    have eq (a : A) : (D a).map x = (D a).map y := Matrix.ext fun _ _ ↦ same_constants _
    have ht (a : A) : T * μ a = D a * T := by
      rw [← Matrix.one_mul (D a * T),← hT',Matrix.mul_assoc,
        ← Matrix.mul_assoc P,← h,Matrix.mul_assoc (μ a),hT,Matrix.mul_one]
    fun apart ↦ apart (P.map x * T.map y)
      (fun a ↦ by
        change P.map x * T.map y * (μ a).map y = (μ a).map x * (P.map x * T.map y)
        rw [Matrix.mul_assoc,← Matrix.map_mul, ht,Matrix.map_mul,← eq,
          ← Matrix.mul_assoc,← map_identity x _ _ (D a) (h a),Matrix.mul_assoc])
      (isUnit_iff_exists_inv.mpr ⟨P.map y * T.map x,by
        rw [Matrix.mul_assoc,← Matrix.mul_assoc (T.map y),← Matrix.map_mul,hT',
          Matrix.map_one _ (_root_.map_zero y) (_root_.map_one y),Matrix.one_mul,
          ← Matrix.map_mul,hT,Matrix.map_one _ (_root_.map_zero x) (_root_.map_one x)]⟩)

theorem nil_of_apart (μ : A →ₐ[k] Matrix n n (RatFunc k)) (moves : Apart μ)
    (small : SmallConstant k A (RatFunc k) (Fintype.card n))
    (F : Matrix n n (RatFunc k)) (comm : ∀ a, F * μ a = μ a * F)
    (nonunit : ¬ IsUnit F) : IsNilpotent F :=
  let ⟨d,hd,hpos⟩ := ((toLin' F).eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_gt_atTop 0)).exists
  let G := F ^ d
  let g := toLin' G
  have hc : IsCompl g.ker g.range := by rw [show g = _ from toLin'_pow F d]; exact hd
  have eq (a : A) (v : n → RatFunc k) : g (μ a *ᵥ v) = μ a *ᵥ g v :=
    have e : G * μ a = μ a * G := (show Commute F (μ a) from comm a).pow_left d
    by rw [toLin'_apply,toLin'_apply,mulVec_mulVec,e,mulVec_mulVec]
  have rg : g.range ≠ ⊤ := fun h ↦ nonunit
    (isUnit_of_mul_isUnit_right (x := F ^ (d-1)) (by
      rw [← pow_succ,Nat.sub_add_cancel hpos]
      exact mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp h)))
  have ker : g.ker = ⊤ := Classical.byContradiction fun hk ↦
    let ⟨_,_,_,P,C,_,inj,ran,hP⟩ := constant_subspace μ small g.ker hk
      (fun a v hv ↦ LinearMap.mem_ker.mpr (by rw [eq,LinearMap.mem_ker.mp hv,mulVec_zero]))
    let ⟨_,_,_,Q,D,_,inj',ran',hQ⟩ := constant_subspace μ small g.range rg
      (fun a _ ⟨v,e⟩ ↦ ⟨_,(eq a v).trans (congrArg ((μ a) *ᵥ ·) e)⟩)
    not_apart_of_constant μ _ (columns_bij hc P Q inj ran inj' ran')
      (fun a ↦ fromBlocks (C a) 0 0 (D a))
      (fun a ↦ columns_constant P Q (μ a) _ _ (hP a) (hQ a)) moves
  ⟨d,toLin'.injective ((LinearMap.ker_eq_top.mp ker).trans (_root_.map_zero toLin').symm)⟩

end LiftingProblem.BT3.Block
