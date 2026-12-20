module
public import LiftingProblem.BT3Independent
/-! # Splitting a stationary family using polynomial columns -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module Matrix MvPolynomial
universe u
variable {k K E A J n m σ : Type u} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Ring A] [Algebra k A] [Fintype J] [Fintype n] [DecidableEq n]

theorem clear {R F ι : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Finite ι] (z : ι → F) :
    ∃ (d : Fˣ) (p : ι → R), ∀ i, algebraMap R F (p i) = d.val * z i := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) z
  have e (i : ι) : ∃ a : R, algebraMap R F a = algebraMap R F d.val * z i := by
    rw [← Algebra.smul_def]
    exact hd i
  choose p hp using e
  exact ⟨Units.mk0 _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property),p,hp⟩

variable [Fintype m]

omit [Fintype n] [DecidableEq n] in
theorem independent_columns (P : Matrix n m (RationalField k σ))
    (hp : LinearIndependent k (fun i r ↦ P r i)) (z : m → RationalField k σ)
    (h : ∀ r, ∑ i, base k σ (P r i) * other k σ (z i) = 0) : ∀ i, z i = 0 := by
  obtain ⟨d,p,he⟩ := clear (R := MvPolynomial σ k) z
  let T := RationalField k σ
  have rel (r : n) : ∑ i, (C (P r i) * MvPolynomial.map (algebraMap k T) (p i)) = 0 := by
    apply IsFractionRing.injective (MvPolynomial σ T) (Double k σ)
    rw [map_sum,map_zero]
    refine Eq.trans (b := (other k σ d.val) * ∑ i, base k σ (P r i) * other k σ (z i))
      ?_ (by rw [h,mul_zero])
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul,← base_const,← other_poly,he,map_mul,mul_left_comm]
  have vanish (a : σ →₀ ℕ) : ∀ i, (p i).coeff a = 0 := by
    apply Fintype.linearIndependent_iff.mp hp (fun i ↦ (p i).coeff a)
    funext r
    have e := congrArg (fun f : MvPolynomial σ T ↦ f.coeff a) (rel r)
    simp only [coeff_sum,coeff_C_mul,coeff_map,AddMonoidAlgebra.coeff_zero] at e
    simp only [Finset.sum_apply,Pi.zero_apply,Algebra.smul_def,mul_comm]
    exact e
  intro i
  have e : p i = 0 := MvPolynomial.ext _ _ fun a ↦ by rw [AddMonoidAlgebra.coeff_zero,vanish a]; rfl
  exact (mul_eq_zero.mp ((he i).symm.trans (by rw [e,map_zero]))).resolve_left d.ne_zero

omit [Fintype n] [DecidableEq n] in
theorem cancel_columns (P : Matrix n m (RationalField k σ))
    (hp : LinearIndependent k (fun i r ↦ P r i)) (V W : Matrix m n (RationalField k σ))
    (h : P.map (base k σ) * V.map (other k σ) = P.map (base k σ) * W.map (other k σ)) :
    V = W := by
  apply sub_eq_zero.mp
  exact Matrix.ext fun i j ↦ independent_columns P hp (fun a ↦ (V - W) a j)
    (fun r ↦ by
      change (P.map (base k σ) * (V - W).map (other k σ)) r j = 0
      rw [Matrix.map_sub _ (map_sub _),Matrix.mul_sub,h,sub_self,Matrix.zero_apply]) i


theorem stable (b : Basis J k A) (D : A →ₐ[k] Matrix n n K) {ι : Type u}
    [Finite ι] (v : ι → n → K) :
    ∃ (W : Submodule k (n → K)), Module.Finite k W ∧ (∀ i, v i ∈ W) ∧
      ∀ a (w : W), D a *ᵥ (w : n → K) ∈ W := by
  let f := fun p : J × ι ↦ D (b p.1) *ᵥ v p.2
  let W := Submodule.span k (Set.range f)
  have mem (a : A) (i : ι) : D a *ᵥ v i ∈ W := by
    have e : D a = ∑ j, b.equivFun a j • D (b j) := by
      simpa only [map_sum,map_smul] using (congrArg D (b.sum_equivFun a)).symm
    rw [e,Matrix.sum_mulVec]
    exact Submodule.sum_mem W fun j _ ↦ by
      rw [Matrix.smul_mulVec]
      exact W.smul_mem _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  refine ⟨W,Module.Finite.span_of_finite k (Set.finite_range f),
    fun i ↦ by simpa only [map_one,one_mulVec] using mem 1 i,fun a w ↦ ?_⟩
  exact Submodule.span_induction (s := Set.range f) (p := fun x _ ↦ D a *ᵥ x ∈ W)
    (fun _ ⟨p,e⟩ ↦ e ▸ (show D a *ᵥ f p ∈ W from by
      dsimp [f]
      rw [mulVec_mulVec,← map_mul]
      exact mem _ _))
    (by rw [mulVec_zero]; exact W.zero_mem)
    (fun _ _ _ _ x y ↦ by rw [mulVec_add]; exact W.add_mem x y)
    (fun _ _ _ x ↦ by rw [mulVec_smul]; exact W.smul_mem _ x) w.property

def columns {W : Submodule k (n → K)} (b : Basis m k W) : Matrix n m K :=
  Matrix.of fun r i ↦ (b i).val r

omit [Fintype n] [DecidableEq n] in
theorem coordinates {W : Submodule k (n → K)} (b : Basis m k W) (w : W) (r : n) :
    ∑ i, columns b r i * algebraMap k K (b.equivFun w i) = w.val r := by
  have e := congrArg (fun z : n → K ↦ z r) (congrArg W.subtype (b.sum_equivFun w))
  simp only [map_sum,map_smul,Finset.sum_apply,Algebra.smul_def] at e
  exact (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans e

omit [DecidableEq n] in
theorem stable_columns {W : Submodule k (n → K)} (b : Basis m k W)
    (D : Matrix n n K) (h : ∀ w : W, D *ᵥ (w : n → K) ∈ W) :
    ∃ C : Matrix m m k, D * columns b = columns b * C.map (algebraMap k K) :=
  let v := fun i ↦ (⟨_,h (b i)⟩ : W)
  ⟨Matrix.of fun i j ↦ b.equivFun (v j) i,
    Matrix.ext fun r j ↦ (coordinates b (v j) r).symm⟩


omit [DecidableEq n] in
theorem polynomial_columns (p : n × n → MvPolynomial σ (RationalField k σ)) :
    ∃ (ι : Type u) (_ : Fintype ι) (v : n × ι → n → RationalField k σ)
      (z : ι → RationalField k σ), ∀ r j,
      algebraMap _ (Double k σ) (p (r,j)) =
        ∑ t, base k σ (v (j,t) r) * other k σ (z t) := by
  classical
  let s := Finset.univ.biUnion fun i ↦ (p i).support
  let z := fun a : σ →₀ ℕ ↦ algebraMap (MvPolynomial σ k) (RationalField k σ) (monomial a 1)
  refine ⟨s,inferInstance,fun jt r ↦ (p (r,jt.1)).coeff jt.2.val,fun t ↦ z t.val,fun r j ↦ ?_⟩
  let q := p (r,j)
  have sub : q.support ⊆ s := Finset.subset_biUnion_of_mem (fun i ↦ (p i).support)
    (Finset.mem_univ (r,j))
  have e : q = ∑ a : s, monomial a.val (q.coeff a.val) := q.as_sum.trans
    ((Finset.sum_subset sub (fun a _ h ↦ by rw [notMem_support_iff.mp h,map_zero])).trans
      (Finset.sum_subtype s (p := fun a ↦ a ∈ s) (fun _ ↦ Iff.rfl) _))
  change algebraMap _ _ q = _
  rw [e,map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    dsimp only [z]
    rw [other_poly,map_monomial,map_one,base_const,← map_mul,C_mul_monomial,mul_one]

omit [Fintype n] [DecidableEq n] in
theorem factor_columns {W : Submodule k (n → RationalField k σ)} (b : Basis m k W)
    {ι : Type u} [Fintype ι] (v : n × ι → W) (z : ι → RationalField k σ) :
    ∃ B : Matrix m n (RationalField k σ), ∀ r j,
      ((columns b).map (base k σ) * B.map (other k σ)) r j =
        ∑ t, base k σ ((v (j,t)).val r) * other k σ (z t) := by
  let B : Matrix m n (RationalField k σ) := Matrix.of fun i j ↦
    ∑ t, algebraMap k _ (b.equivFun (v (j,t)) i) * z t
  refine ⟨B,fun r j ↦ ?_⟩
  simp only [B,Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← coordinates b (v (j,t)) r,map_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul,map_mul,other_const,AlgHom.commutes,mul_assoc]

end LiftingProblem.BT3.Parameter
