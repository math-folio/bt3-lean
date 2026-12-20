module

public import LiftingProblem.BT3MatrixCriterion

/-! # The finite Hom tests before any choice of denominators -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Block
open Polynomial Matrix LinearMap Module
universe u
variable {k S A n J : Type u} [Field k] [Field S] [Ring A] [Algebra k A]
  [Fintype n] [DecidableEq n] [Fintype J]

omit [DecidableEq n] in
theorem clear_all (M : J → Matrix n n (RatFunc k)) :
    ∃ s : k[X], s ≠ 0 ∧ ∃ B, Clears s B RatFunc.X M :=
  let ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X])
    (fun z : J × n × n ↦ M z.1 z.2.1 z.2.2)
  ⟨d.val, mem_nonZeroDivisors_iff_ne_zero.mp d.property,
    fun r i j ↦ (hd (r,i,j)).choose, fun r i j ↦ by
      rw [RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap, mul_comm]
      exact (hd (r,i,j)).choose_spec.trans (Algebra.smul_def _ _)⟩

variable [Algebra k S]

def second (k S : Type u) [Field k] [Field S] [Algebra k S] : RatFunc k →+* RatFunc S :=
  IsFractionRing.lift (g := (algebraMap S[X] (RatFunc S)).comp
    (Polynomial.mapRingHom (algebraMap k S)))
    ((IsFractionRing.injective S[X] _).comp
      (Polynomial.map_injective _ (algebraMap k S).injective))

theorem second_eval (p : k[X]) :
    second k S (aeval RatFunc.X p) =
      algebraMap S[X] (RatFunc S) (p.map (algebraMap k S)) := by
  rw [RatFunc.aeval_X_left_eq_algebraMap,second,IsFractionRing.lift_algebraMap]
  rfl

theorem read_rows {m : Type u} (D : Matrix m (n × n) S[X]) (v : n × n → RatFunc S) :
    v ∈ (toLin' (D.map (algebraMap S[X] (RatFunc S)))).ker ↔ rows D v = 0 := by
  simp only [LinearMap.mem_ker,toLin'_apply,funext_iff,rows,mulVec,dotProduct,Matrix.map_apply,
    Algebra.smul_def]

omit [Fintype J] in
theorem from_hom {M : J → Matrix n n (RatFunc k)} {s : k[X]} {B : J → n → n → k[X]}
    (hs : s ≠ 0) (hc : Clears s B RatFunc.X M) (W : J → n → n → S)
    (Z P : n → n → Prop) (θ : RatFunc k →+* RatFunc S)
    (hθ : ∀ p : k[X], θ (aeval RatFunc.X p) =
      algebraMap S[X] (RatFunc S) (p.map (algebraMap k S)))
    (hom : ∀ F : Matrix n n (RatFunc S), (∀ i j, Z i j → F i j = 0) →
      (∀ r, F * (M r).map θ = (Matrix.of (W r)).map (algebraMap S (RatFunc S)) * F) →
      ∀ i j, P i j → F i j = 0) :
    Implication s B W Z P := by
  classical
  intro v hv
  have he := (read_rows _ _).mp hv
  have hz (i j : n) (h : Z i j) : v (i,j) = 0 := by
    have e : rows (select Z : Matrix _ _ S[X]) v (i,j) = 0 := congrFun he (.inr (i,j))
    rwa [select_apply,ite_eq_left h] at e
  let F := Matrix.of fun i j ↦ v (i,j)
  have hd : θ (aeval RatFunc.X s) ≠ 0 :=
    (map_ne_zero_iff θ θ.injective).mpr (by
      rw [RatFunc.aeval_X_left_eq_algebraMap]
      exact (map_ne_zero_iff _ (IsFractionRing.injective k[X] _)).mpr hs)
  have eq (r : J) : F * (M r).map θ = (Matrix.of (W r)).map (algebraMap S (RatFunc S)) * F := by
    refine Matrix.ext fun i j ↦ ?_
    have e := congrFun he (.inl (r,i,j))
    simp only [rows,system,Matrix.of_apply,sub_smul,Finset.sum_sub_distrib,ite_smul,
      zero_smul,Fintype.sum_prod_type,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.zero_apply,
      sub_eq_zero] at e
    rw [Finset.sum_comm] at e
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,Algebra.smul_def,map_mul,
      RatFunc.algebraMap_C,← hθ,hc r] at e
    apply mul_right_cancel₀ hd
    simp only [Matrix.mul_apply,Matrix.map_apply,Finset.sum_mul,F,Matrix.of_apply]
    convert e using 1
    · exact Finset.sum_congr rfl fun l _ ↦ by ac_rfl
    · exact Finset.sum_congr rfl fun l _ ↦ by
        change algebraMap S (RatFunc S) _ * _ * _ = algebraMap S (RatFunc S) _ * _ * _
        ac_rfl
  refine (read_rows _ _).mpr (_root_.funext fun ij ↦ ?_)
  rw [select_apply]
  exact ite_eq_right_iff.mpr (hom F hz eq _ _)

/-- Coordinates for I1. Positive levels span W and are ordered by the
radical filtration on W. All tests concern finite-dimensional representations. -/
structure Generic (k A n J : Type u) [Field k] [Ring A] [Algebra k A]
    [Fintype n] [DecidableEq n] where
  b : Basis J k A
  μ : A →ₐ[k] Matrix n n (RatFunc k)
  lev : n → ℕ
  proper : ∃ i, lev i = 0
  fixed : ∀ r i j, lev j ≠ 0 → ∃ c : k, μ (b r) i j = algebraMap k (RatFunc k) c
  control : LocalRows lev (fun r ↦ μ (b r))
  mixed : ∀ F : Matrix n n (RatFunc (RatFunc k)),
    (∀ r, F * (μ (b r)).map (second k (RatFunc k)) =
      (μ (b r)).map (algebraMap (RatFunc k) (RatFunc (RatFunc k))) * F) →
    ∀ i j, lev i = 0 → F i j = 0
  lowers : ∀ F : Matrix n n (RatFunc k), (∀ i j, lev i = 0 → F i j = 0) →
    (∀ r, F * μ (b r) = μ (b r) * F) → ∀ i j, forbidden lev i j → F i j = 0

theorem Generic.test (D : Generic k A n J) : Nonempty (TestData k A n J) := by
  classical
  obtain ⟨s,hs,B,hc⟩ := clear_all (fun r ↦ D.μ (D.b r))
  obtain ⟨a,ha⟩ := D.proper
  choose! W hw using D.fixed
  refine ⟨⟨D.b,D.μ,D.lev,a,ha,W,hw,s,hs,B,hc,D.control,?_,?_⟩⟩
  · exact from_hom hs hc _ _ _ _ second_eval (fun F _ h ↦ D.mixed F h)
  · refine from_hom hs hc W _ _ (RingHom.id _) (fun p ↦ ?_) (fun F hz he ↦
      D.lowers F hz (fun r ↦ (he r).trans ?_))
    · rw [RingHom.id_apply,RatFunc.aeval_X_left_eq_algebraMap,show algebraMap k k = RingHom.id _ from rfl,
        Polynomial.map_id]
    · refine Matrix.ext fun i j ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      change algebraMap k (RatFunc k) (W r i l) * F l j = D.μ (D.b r) i l * F l j
      by_cases h : D.lev l = 0
      · rw [hz l j h,mul_zero,mul_zero]
      · rw [hw r i l h]

theorem Generic.maximum [Module.Finite k A] (D : Generic k A n J)
    (ι : Type u) [Infinite ι] : Triple.Maximum k A ι :=
  D.test.some.maximum ι

end LiftingProblem.BT3.Block
