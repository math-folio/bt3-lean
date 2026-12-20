module
public import LiftingProblem.BT3Characters

/-! # Specializing a representation at independent pairs of rational functions -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Filter Module Matrix MvPolynomial
universe u
variable {k K E A J n α σ : Type u} [Field k] [Field K] [Field E] [Algebra k K]
  [Algebra k E] [Ring A] [Algebra k A] [Fintype J] [Fintype n] [DecidableEq n]

def push (l : Filter α) (f : K →ₐ[k] E) : Germ l K →ₐ[k] Germ l E where
  toFun x := Germ.map f x
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ map_one f)
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ map_zero f)
  map_add' x y := Germ.inductionOn x fun _ ↦ Germ.inductionOn y fun _ ↦
    Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ map_add f _ _)
  map_mul' x y := Germ.inductionOn x fun _ ↦ Germ.inductionOn y fun _ ↦
    Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ map_mul f _ _)
  commutes' c := Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ by
    simpa only [Algebra.algebraMap_eq_smul_one] using! f.commutes c)

omit [Fintype J] in
theorem extend_mult {R : Type u} [Semiring R] [Algebra k R] (b : Basis J k A)
    (f : A →ₗ[k] R) (h : ∀ i j, f (b i * b j) = f (b i) * f (b j)) :
    ∀ x y, f (x*y) = f x * f y :=
  let g : A →ₗ[k] A →ₗ[k] R := (LinearMap.llcomp k A A R f).comp (LinearMap.mul k A)
  let e : A →ₗ[k] A →ₗ[k] R := (LinearMap.lcomp k R f).comp ((LinearMap.mul k R).comp f)
  have eq : g = e := b.ext fun i ↦ b.ext fun j ↦ h i j
  fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun eq x) y

variable {U : Ultrafilter α}

theorem lift_rep (b : Basis J k A) (D : A →ₐ[k] Matrix n n (Germ U.toFilter K)) :
    ∃ f : α → A →ₗ[k] Matrix n n K, (∀ a, mat U.toFilter (fun i ↦ f i a) = D a) ∧
      ∀ᶠ i in U.toFilter, ∃ g : A →ₐ[k] Matrix n n K, g.toLinearMap = f i := by
  let l := U.toFilter
  choose v hv using fun j ↦ rep_mat l (D (b j))
  let f := fun i ↦ b.constr k (fun j ↦ v j i)
  let h : A →ₗ[k] Matrix n n (Germ l K) :=
    { toFun := fun a ↦ mat l (fun i ↦ f i a)
      map_add' := fun a c ↦ Matrix.ext fun r s ↦ Germ.coe_eq.mpr (Eventually.of_forall
        fun i ↦ congrArg (fun m : Matrix n n K ↦ m r s) (map_add (f i) a c))
      map_smul' := fun r a ↦ Matrix.ext fun t s ↦ Germ.coe_eq.mpr (Eventually.of_forall
        fun i ↦ congrArg (fun m : Matrix n n K ↦ m t s) (map_smul (f i) r a)) }
  have eq : h = D.toLinearMap := b.ext fun j ↦
    ((mat_eq l (D := fun i ↦ f i (b j))).mpr
      (Eventually.of_forall fun i ↦ b.constr_basis _ (fun j ↦ v j i) j)).trans (hv j)
  have same (a) : mat l (fun i ↦ f i a) = D a := LinearMap.congr_fun eq a
  have one : ∀ᶠ i in l, f i 1 = 1 :=
    (mat_eq l).mp ((same 1).trans ((map_one D).trans (mat_one l).symm))
  have mult : ∀ᶠ i in l, ∀ r s, f i (b r * b s) = f i (b r) * f i (b s) :=
    eventually_all.mpr fun r ↦ eventually_all.mpr fun s ↦
      (mat_eq l).mp (by rw [same,mat_mul,same,same,map_mul])
  exact ⟨f,same,(one.and mult).mono fun i hi ↦
    ⟨AlgHom.ofLinearMap (f i) hi.1 (extend_mult b _ hi.2),rfl⟩⟩

def right (k : Type u) [Field k] : RatFunc k →ₐ[k] RatFunc (RatFunc k) :=
  { Block.second k (RatFunc k) with
    commutes' := fun c ↦
      (Block.same_constants c).symm.trans
        (IsScalarTower.algebraMap_apply k (RatFunc k) (RatFunc (RatFunc k)) c).symm }

def left (k : Type u) [Field k] : RatFunc k →ₐ[k] RatFunc (RatFunc k) :=
  IsScalarTower.toAlgHom k (RatFunc k) (RatFunc (RatFunc k))

def Stationary (k A n : Type u) [Field k] [Ring A] [Algebra k A] [Fintype n] [DecidableEq n] :=
  ∀ M : A →ₐ[k] Matrix n n (RatFunc k),
    Similar (fun a ↦ (M a).map (right k)) (fun a ↦ (M a).map (left k))

theorem stationary_germ (b : Basis J k A) (h : Stationary k A n)
    (D : A →ₐ[k] Matrix n n (Germ U.toFilter (RatFunc k))) :
    Similar (fun a ↦ (D a).map (push U.toFilter (right k)))
      (fun a ↦ (D a).map (push U.toFilter (left k))) := by
  obtain ⟨f,hf,ev⟩ := lift_rep b D
  have e : ∀ᶠ i in U.toFilter, Similar (fun a ↦ (f i a).map (right k))
      (fun a ↦ (f i a).map (left k)) :=
    ev.mono fun i ⟨g,hg⟩ ↦ hg ▸ h g
  have he := similar_eventually (M := fun i a ↦ (f i a).map (right k))
    (N := fun i a ↦ (f i a).map (left k)) e
  simp_rw [← hf]
  exact he

def variableAt (k : Type u) [Field k] (i : σ) : RationalField k σ :=
  algebraMap (MvPolynomial σ k) (RationalField k σ) (X i)

def substitute {x : σ → K} (h : AlgebraicIndependent k x) :
    RationalField k σ →ₐ[k] K :=
  IsFractionRing.liftAlgHom (algebraicIndependent_iff_injective_aeval.mp h)

theorem substitute_poly {x : σ → K} (h : AlgebraicIndependent k x) (p : MvPolynomial σ k) :
    substitute h (algebraMap _ (RationalField k σ) p) = aeval x p :=
  IsFractionRing.lift_algebraMap (g := (aeval x : MvPolynomial σ k →ₐ[k] K).toRingHom)
    (algebraicIndependent_iff_injective_aeval.mp h) p

theorem substitute_var {x : σ → K} (h : AlgebraicIndependent k x) (i : σ) :
    substitute h (variableAt k i) = x i :=
  (substitute_poly h (X i)).trans (aeval_X x i)

theorem pair_germs (k σ : Type u) [Field k] :
    ∃ (U : Ultrafilter (Conditions k σ))
      (z : RationalField k σ →ₐ[k] Germ U.toFilter (RatFunc k)),
      AlgebraicIndependent k (Sum.elim (fun i ↦ push U.toFilter (left k) (z (variableAt k i)))
        (fun i ↦ push U.toFilter (right k) (z (variableAt k i)))) := by
  classical
  obtain ⟨v,hv⟩ := choices k σ
  let U := Ultrafilter.of (atTop : Filter (Conditions k σ))
  let l := U.toFilter
  let x := fun i ↦ Germ.ofFun (l := l) (fun s ↦ v s i)
  let y := Sum.elim (fun i ↦ push l (left k) (x i)) (fun i ↦ push l (right k) (x i))
  let g := fun a s ↦ pair (first k) (Block.second k (RatFunc k)) (v s) a
  have hy : AlgebraicIndependent k y := by
    have eq : aeval (R := k) y = (germs k l _).comp (aeval g) :=
      MvPolynomial.algHom_ext fun i ↦ by
        rw [aeval_X,AlgHom.comp_apply,aeval_X]
        cases i <;> rfl
    refine algebraicIndependent_iff_injective_aeval.mpr ((injective_iff_map_eq_zero _).mpr
      fun p hp ↦ Classical.byContradiction fun np ↦ ?_)
    rw [eq,AlgHom.comp_apply] at hp
    have hh : ∀ᶠ s in l, (aeval g p) s = 0 :=
      (Germ.coe_eq (l := l) (f := aeval g p) (g := 0)).mp hp
    obtain ⟨s,hs,ns⟩ := (hh.and ((hv p np).filter_mono (Ultrafilter.of_le _))).exists
    have e := MvPolynomial.comp_aeval g (Pi.evalAlgHom k _ s)
    exact ns ((congrArg (fun f ↦ f p) e.symm).trans hs)
  have hx : AlgebraicIndependent k x := AlgebraicIndependent.of_comp (push l (left k))
    (hy.comp Sum.inl Sum.inl_injective)
  refine ⟨U,substitute hx,?_⟩
  simp only [substitute_var]
  exact hy

end LiftingProblem.BT3.Parameter
