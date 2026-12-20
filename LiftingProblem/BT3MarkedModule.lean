module

public import LiftingProblem.BT3Marks
public import LiftingProblem.BT3Separation
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Marked modules for the mixed annihilator argument (BT3, I3–I5) -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked

open TensorProduct LinearMap Module
universe u
variable {k K H L B ι : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup H] [Module k H] [AddCommGroup L] [Module k L]

def read (η : Dual k K) : K ⊗[k] H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap.comp (η.rTensor H)

theorem read_pure (η : Dual k K) (a : K) (x : H) :
    read η (a ⊗ₜ[k] x) = η a • x := rfl

def test (K : Type u) [Field K] [Algebra k K] (φ : Dual k H) :
    K ⊗[k] H →ₗ[K] K :=
  ((Algebra.linearMap k K).comp φ).liftBaseChange K

theorem test_pure (φ : Dual k H) (a : K) (x : H) :
    test K φ (a ⊗ₜ[k] x) = a * algebraMap k K (φ x) := rfl

theorem test_read (η : Dual k K) (φ : Dual k H) (z : K ⊗[k] H) :
    φ (read η z) = η (test K φ z) :=
  TensorProduct.inductionOn (motive := fun v ↦ φ (read η v) = η (test K φ v)) z
    (fun a x ↦ by simp only [read_pure, map_smul, test_pure, mul_comm a,
      ← Algebra.smul_def, smul_eq_mul, mul_comm (η a)])
    (fun _ _ hx hy ↦ by simp only [map_add, hx, hy])

theorem read_ext {z w : K ⊗[k] H} (h : ∀ η : Dual k K, read η z = read η w) : z = w :=
  let b := Module.Free.chooseBasis k K
  let d := Module.Free.chooseBasis k H
  have eq : ∀ v : K ⊗[k] H, ∀ i j, (b.tensorProduct d).repr v (i,j) =
      d.coord j (read (b.coord i) v) := fun v i j ↦
    TensorProduct.inductionOn (motive := fun t ↦ (b.tensorProduct d).repr t (i,j) = d.coord j (read (b.coord i) t)) v
      (fun a x ↦ by simp only [Basis.tensorProduct_repr_tmul_apply, read_pure, map_smul,
        Basis.coord_apply, smul_eq_mul, mul_comm])
      (fun _ _ ha hb ↦ by simp only [map_add, Finsupp.add_apply, ha, hb])
  (b.tensorProduct d).ext_elem fun ⟨i,j⟩ ↦ (eq z i j).trans
    ((congrArg (d.coord j) (h _)).trans (eq w i j).symm)

abbrev Index (δ : Type*) := Fin 4 ⊕ δ

/-- The main ring and the rings in which poles at one chosen mark are forbidden.
q i denotes 1 / pᵢ, with none reserved for the moving graph. -/
structure Chart (k K : Type u) [Field k] [Field K] [Algebra k K] (δ : Type*) where
  R : Subalgebra k K
  t : K
  ht : t ∈ R
  q : Option (Index δ) → K
  D : Option (Index δ) → Subalgebra k K
  base : ∀ i, R ≤ D i
  other : ∀ i j, i ≠ j → q j ∈ D i
  inter : ∀ a, (∀ i, a ∈ D i) → a ∈ R

variable {δ : Type*} (C : Chart k K δ) (P : δ → Submodule k L)
  (b : Basis ι k L) (f g : ι → k)

def graphVec (t a : K) (w : L) : K ⊗[k] (L × L) :=
  (a ⊗ₜ[k] (w,0)) + ((t*a) ⊗ₜ[k] (0,w))

def generators : Set (K ⊗[k] (L × L)) :=
  {z | (∃ a ∈ C.R, ∃ x, z = a ⊗ₜ[k] x) ∨
    (∃ i n, ∃ a ∈ C.R, ∃ x ∈ doubled b P f i, z = (C.q (some i) ^ (n : ℕ) * a) ⊗ₜ[k] x) ∨
    ∃ n, ∃ a ∈ C.R, ∃ w, z = graphVec (k := k) C.t (C.q none ^ (n : ℕ) * a) w}

/-- The actual sum R ⊗ H + ∑ R[1/pᵢ] Hᵢ,f, as a k-subspace of the ambient tensor space. -/
def space : Submodule k (K ⊗[k] (L × L)) := Submodule.span k (generators C P b f)

theorem base_mem (a : K) (ha : a ∈ C.R) (x : L × L) : a ⊗ₜ[k] x ∈ space C P b f :=
  Submodule.subset_span (s := generators C P b f) (Or.inl ⟨a,ha,x,rfl⟩)

theorem mark_mem (i : Index δ) (n : ℕ) (a : K) (ha : a ∈ C.R) (x : L × L)
    (hx : x ∈ doubled b P f i) :
    (C.q (some i) ^ n * a) ⊗ₜ[k] x ∈ space C P b f :=
  Submodule.subset_span (s := generators C P b f) (Or.inr (.inl ⟨i,n,a,ha,x,hx,rfl⟩))

theorem graph_mem (n : ℕ) (a : K) (ha : a ∈ C.R) (w : L) :
    graphVec (k := k) C.t (C.q none ^ n * a) w ∈ space C P b f :=
  Submodule.subset_span (s := generators C P b f) (Or.inr (.inr ⟨n,a,ha,w,rfl⟩))

theorem stable (r : K) (hr : r ∈ C.R) {z} (hz : z ∈ space C P b f) :
    r • z ∈ space C P b f :=
  Submodule.span_induction (p := fun z _ ↦ r • z ∈ space C P b f)
    (s := generators C P b f) (R := k)
    (fun _ h ↦ h.elim
      (fun ⟨a,ha,x,e⟩ ↦ e.symm ▸ (show r • (a ⊗ₜ[k] x) ∈ space C P b f from
        (smul_tmul' (R := k) r a x).symm ▸ base_mem C P b f _ (C.R.mul_mem hr ha) x))
      (fun h' ↦ h'.elim
        (fun ⟨i,n,a,ha,x,hx,e⟩ ↦ e.symm ▸ (show r • ((C.q (some i) ^ n * a) ⊗ₜ[k] x) ∈
          space C P b f from by simpa only [smul_tmul', smul_eq_mul, mul_left_comm r] using mark_mem C P b f i n _ (C.R.mul_mem hr ha) x hx))
        (fun ⟨n,a,ha,w,e⟩ ↦ e.symm ▸ (show r • graphVec (k := k) C.t (C.q none ^ n * a) w ∈
          space C P b f from by simpa only [graphVec, smul_add, smul_tmul', smul_eq_mul, mul_left_comm r] using graph_mem C P b f n _ (C.R.mul_mem hr ha) w))))
    (by simp)
    (fun x y _ _ hx hy ↦ (smul_add r x y).symm ▸ (space C P b f).add_mem hx hy)
    (fun c x _ hx ↦ (smul_comm r c x).symm ▸ (space C P b f).smul_mem c hx) hz


theorem pure_value (l : K ⊗[k] H →ₗ[K] K) (a : K) (x : H) :
    l (a ⊗ₜ[k] x) = a * l (1 ⊗ₜ[k] x) := by
  simpa only [smul_tmul', smul_eq_mul, mul_one] using l.map_smul a ((1 : K) ⊗ₜ[k] x)

/-- On U all denominators except the designated one are allowed after projection. -/
theorem projected (i : Option (Index δ)) (l : K ⊗[k] (L × L) →ₗ[K] K)
    (hr : ∀ x, l (1 ⊗ₜ[k] x) ∈ C.D i)
    (hm : ∀ j, i = some j → ∀ x ∈ doubled b P f j, l (1 ⊗ₜ[k] x) = 0)
    (hg : i = none → ∀ w, l (graphVec (k := k) C.t 1 w) = 0)
    {z} (hz : z ∈ space C P b f) : l z ∈ C.D i :=
  letI := Classical.propDecidable
  have factor : ∀ a w, l (graphVec (k := k) C.t a w) = a * l (graphVec (k := k) C.t 1 w) :=
    fun a w ↦ by simpa only [graphVec, smul_add, smul_tmul', smul_eq_mul, mul_one, mul_comm a C.t]
      using l.map_smul a (graphVec (k := k) C.t 1 w)
  have regular : ∀ w : L, l (graphVec (k := k) C.t 1 w) ∈ C.D i :=
    fun w ↦ (map_add l _ _).symm ▸ (C.D i).add_mem (hr (w,0))
      ((pure_value l (C.t*1) (0,w)).symm ▸ (C.D i).mul_mem
        (C.base i (C.R.mul_mem C.ht C.R.one_mem)) (hr (0,w)))
  Submodule.span_induction (p := fun z _ ↦ l z ∈ C.D i) (R := k) (s := generators C P b f)
    (fun _ h ↦ h.elim
      (fun ⟨a,ha,x,e⟩ ↦ (congrArg l e |>.trans (pure_value l a x)).symm ▸
        (C.D i).mul_mem (C.base i ha) (hr x))
      (fun h' ↦ h'.elim
        (fun ⟨j,n,a,ha,x,hx,e⟩ ↦ (congrArg l e |>.trans (pure_value l _ x)).symm ▸
          if h : i = some j then by simp only [hm j h x hx, mul_zero, zero_mem]
          else (C.D i).mul_mem ((C.D i).mul_mem ((C.D i).pow_mem (C.other i _ h) n)
            (C.base i ha)) (hr x))
        (fun ⟨n,a,ha,w,e⟩ ↦ (congrArg l e |>.trans (factor _ w)).symm ▸
          if h : i = none then by simp only [hg h w, mul_zero, zero_mem]
          else (C.D i).mul_mem ((C.D i).mul_mem ((C.D i).pow_mem (C.other i _ h) n)
            (C.base i ha)) (regular w))))
    (by simp)
    (fun x y _ _ hx hy ↦ (map_add l x y).symm ▸ (C.D i).add_mem hx hy)
    (fun c x _ hx ↦ (l.map_smul_of_tower c x).symm ▸ (C.D i).smul_mem hx c) hz


theorem test_one (φ : Dual k H) (x : H) :
    test K φ (1 ⊗ₜ[k] x) = algebraMap k K (φ x) := one_mul _

theorem projected_mark (i : Index δ) (φ : Dual k (L × L))
    (hφ : φ ∈ (doubled b P f i).dualAnnihilator)
    {z} (hz : z ∈ space C P b f) : test K φ z ∈ C.D (some i) :=
  projected C P b f _ (test K φ)
    (fun x ↦ (test_one (K := K) φ x).symm ▸ (C.D (some i)).algebraMap_mem _)
    (fun _ h x hx ↦ (test_one (K := K) φ x).trans (by
      rw [(Submodule.mem_dualAnnihilator φ).mp hφ x ((Option.some.inj h).symm ▸ hx), map_zero]))
    (fun h ↦ (by cases h)) hz

def slope (t : K) (φ : Dual k L) : K ⊗[k] (L × L) →ₗ[K] K :=
  test K (φ.comp (snd k L L)) - t • test K (φ.comp (fst k L L))

theorem slope_pure (t : K) (φ : Dual k L) (a : K) (x : L × L) :
    slope t φ (a ⊗ₜ[k] x) =
      a * algebraMap k K (φ x.2) - t * (a * algebraMap k K (φ x.1)) := rfl

theorem projected_graph (φ : Dual k L)
    {z} (hz : z ∈ space C P b f) : slope C.t φ z ∈ C.D none :=
  projected C P b f none (slope C.t φ)
    (fun x ↦ (slope_pure C.t φ 1 x).symm ▸ (C.D none).sub_mem
      ((C.D none).mul_mem (C.D none).one_mem ((C.D none).algebraMap_mem _))
      ((C.D none).mul_mem (C.base none C.ht)
        ((C.D none).mul_mem (C.D none).one_mem ((C.D none).algebraMap_mem _))))
    (fun _ h ↦ by cases h)
    (fun _ w ↦ by simp [graphVec, slope_pure]) hz


variable [CommRing B] [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    {J : Type*}

/-- Concrete algebraic inputs from Kₓ[y]/P. The right parameter acts by σ.
The basis representatives v are integral at every chosen mark. -/
structure Curve (C : Chart k K δ) (B : Type u) [CommRing B] [Algebra K B]
    [Algebra k B] [IsScalarTower k K B] (J : Type*) where
  σ : K →ₐ[k] B
  ε : B →ₐ[K] K
  diag : ∀ a, ε (σ a) = a
  gen : Algebra.adjoin K ({σ C.t} : Set B) = ⊤
  basis : Basis J K B
  v : J → K
  reg : ∀ j, v j ∈ C.R
  rep : ∀ j, σ (v j) = basis j
  noeth : ∀ i, IsNoetherianRing (C.D i).toSubring
  S : ∀ i, Subalgebra (C.D i).toSubring B
  p : ∀ i, S i
  inv : ∀ i, (p i : B) * σ (C.q i) = 1
  points : ∀ i, ∀ I : Ideal B, I.IsMaximal → ∃ M : Ideal (S i), M ≠ ⊤ ∧ p i ∈ M ∧
    ∀ z : S i, (z : B) ∈ I → z ∈ M

variable {C P b f g} (E : Curve C B J)

abbrev Family (k K B H : Type u) [Field k] [Field K] [Algebra k K] [CommRing B]
    [Algebra K B] [AddCommGroup H] [Module k H] :=
  B →ₗ[K] H →ₗ[k] K ⊗[k] H

def applyFamily (F : Family k K B H) : Module.End k (K ⊗[k] H) :=
  TensorProduct.lift ((F.restrictScalars k).comp E.σ.toLinearMap)

theorem apply_pure (F : Family k K B H) (a : K) (x : H) :
    applyFamily E F (a ⊗ₜ[k] x) = F (E.σ a) x := rfl

def component (F : Family k K B H) (x : H) : B →ₗ[K] K ⊗[k] H where
  toFun z := F z x
  map_add' z w := LinearMap.congr_fun (map_add F z w) x
  map_smul' a z := LinearMap.congr_fun (map_smul F a z) x


variable [Finite J] {F : Family k K B (L × L)}

/-- Preservation of the localized spaces forces preservation of every
constant mark after taking arbitrary coefficient functionals. -/
theorem respects_of_maps
    (h : ∀ z ∈ space C P b f, applyFamily E F z ∈ space C P b g)
    (a : B) (η : Dual k K) :
    Respects (doubled b P f) (doubled b P g) ((read η).comp (F a)) :=
  fun i x hx ↦ (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun φ hφ ↦
    let j := some i
    letI := E.noeth j
    let l := (test K φ).comp (component F x)
    have bounded : ∀ n m, l (E.σ (C.q j) ^ (n : ℕ) * E.basis m) ∈ (C.D j).toSubring :=
      fun n m ↦
        have he : E.σ (C.q j ^ n * E.v m) = E.σ (C.q j) ^ n * E.basis m := by
          rw [map_mul, map_pow, E.rep]
        he ▸ (show l (E.σ (C.q j ^ n * E.v m)) ∈ (C.D j).toSubring from
          projected_mark C P b g i φ hφ (h _ (mark_mem C P b f i n _ (E.reg m) x hx)))
    have hz := separation_of_points (C.D j).toSubring (E.S j) E.basis (E.p j) _
      (E.inv j) (E.points j) l bounded
    (test_read η φ (F a x)).trans ((congrArg η (LinearMap.congr_fun hz a)).trans η.map_zero)

theorem tensor_scalar [Nonempty ι] (hr : ScalarRigid P)
    (h : ∀ z ∈ space C P b f, applyFamily E F z ∈ space C P b g) :
    ∃ e : B →ₗ[K] K, (∀ a x, F a x = (e a) ⊗ₜ[k] x) ∧ (f ≠ g → e = 0) :=
  let w : L × L := (b (Classical.arbitrary ι),0)
  have hw : w ≠ 0 := fun he ↦ b.ne_zero _ (congrArg Prod.fst he)
  (Module.Projective.exists_dual_eq_one k hw).elim fun φ hφ ↦
    let e := (test K φ).comp (component F w)
    have he : ∀ a (η : Dual k K), ∀ x, read η (F a x) = η (e a) • x :=
      fun a η ↦
        let ⟨c,hc⟩ := ((doubled_iff hr).mp (respects_of_maps E h a η)).1
        have hw' : read η (F a w) = c • w := hc w
        have eq : η (e a) = c := (test_read η φ (F a w)).symm.trans
          (by rw [hw', map_smul, hφ, smul_eq_mul, mul_one])
        fun x ↦ (hc x).trans (congrArg (fun t ↦ t • x) eq.symm)
    ⟨e, fun a x ↦ read_ext fun η ↦ he a η x, fun hn ↦ LinearMap.ext fun a ↦
      (Module.forall_dual_apply_eq_zero_iff k (e a)).mp fun η ↦
        have hz := ((doubled_iff hr).mp (respects_of_maps E h a η)).2 hn
        have hw' : read η (F a w) = 0 := LinearMap.congr_fun hz w
        (test_read η φ (F a w)).symm.trans ((congrArg φ hw').trans φ.map_zero)⟩


omit [Finite J] in
theorem graph_bound (e : B →ₗ[K] K)
    (he : ∀ a x, F a x = (e a) ⊗ₜ[k] x)
    (h : ∀ z ∈ space C P b f, applyFamily E F z ∈ space C P b g)
    (w : L) (φ : Dual k L) (hφ : φ w = 1) (n : ℕ) (m : J) :
    e (E.σ C.t * (E.σ (C.q none) ^ n * E.basis m)) -
      E.ε (E.σ C.t) * e (E.σ (C.q none) ^ n * E.basis m) ∈ C.D none := by
  simpa only [graphVec, map_add, apply_pure, he, slope_pure, hφ, map_zero, map_one,
    mul_zero, mul_one, neg_zero, zero_add, add_zero, map_mul, map_pow, E.rep, E.diag, sub_eq_add_neg,
    add_comm] using projected_graph C P b g φ
      (h _ (graph_mem C P b f n _ (E.reg m) w))

theorem scalar_ambient [Nonempty ι] (hr : ScalarRigid P)
    (h : ∀ z ∈ space C P b f, applyFamily E F z ∈ space C P b g) :
    ∃ c : K, (∀ z, applyFamily E F z = c • z) ∧ (f ≠ g → c = 0) :=
  let w := b (Classical.arbitrary ι)
  let ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (show w ≠ 0 from b.ne_zero _)
  let ⟨e,he,hne⟩ := tensor_scalar E hr h
  letI := E.noeth none
  have eq := graph_scalar (C.D none).toSubring (E.S none) E.basis (E.p none) _
    (E.inv none) (E.points none) _ E.gen E.ε e (graph_bound E e he h w φ hφ)
  ⟨e 1, fun z ↦ TensorProduct.inductionOn (motive := fun v ↦ applyFamily E F v = e 1 • v) z
    (fun a x ↦ by rw [apply_pure, he, eq, E.diag, smul_tmul', smul_eq_mul, mul_comm])
    (fun _ _ hx hy ↦ by rw [map_add, smul_add, hx, hy]),
    fun h' ↦ LinearMap.congr_fun (hne h') 1⟩


theorem scalar_mem [Nonempty ι] {c : K}
    (h : ∀ x, c ⊗ₜ[k] x ∈ space C P b g) : c ∈ C.R :=
  C.inter c fun i ↦ match i with
  | none =>
    let w := b (Classical.arbitrary ι)
    let ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (show w ≠ 0 from b.ne_zero _)
    by simpa only [slope_pure, map_zero, hφ, map_one, mul_one, mul_zero, sub_zero] using
      projected_graph C P b g φ (h (0,w))
  | some j =>
    let M := doubled b P g j
    have hm : M ≠ ⊤ := doubled_proper j
    have ex : ∃ x, x ∉ M := Classical.byContradiction fun hn ↦
      hm (top_unique fun x _ ↦ Classical.byContradiction fun hx ↦ hn ⟨x,hx⟩)
    ex.elim fun x hx ↦
      let ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k
        (show M.mkQ x ≠ 0 from fun he ↦ hx ((Submodule.Quotient.mk_eq_zero M).mp he))
      have ha : φ.comp M.mkQ ∈ M.dualAnnihilator :=
        (Submodule.mem_dualAnnihilator _).mpr fun a h' ↦
          (congrArg φ ((Submodule.Quotient.mk_eq_zero M).mpr h')).trans φ.map_zero
      have one : (φ.comp M.mkQ) x = 1 := hφ
      by simpa only [test_pure, one, map_one, mul_one] using projected_mark C P b g j _ ha (h x)

/-- All compatible maps are genuine R-scalars, zero between distinct labels. -/
theorem scalar [Nonempty ι] (hr : ScalarRigid P)
    (h : ∀ z ∈ space C P b f, applyFamily E F z ∈ space C P b g) :
    ∃ c ∈ C.R, (∀ z, applyFamily E F z = c • z) ∧ (f ≠ g → c = 0) :=
  let ⟨c,hc,hn⟩ := scalar_ambient E hr h
  ⟨c, scalar_mem (C := C) (P := P) (b := b) (g := g) fun x ↦ by
    simpa only [hc, smul_tmul', smul_eq_mul, mul_one] using h _ (base_mem C P b f 1 C.R.one_mem x),
    hc,hn⟩

end LiftingProblem.BT3.Marked
