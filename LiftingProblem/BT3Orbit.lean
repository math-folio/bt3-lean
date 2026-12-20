module
public import LiftingProblem.BT3PencilRank

/-! # A1. Infinitesimal variation in an affine family of representations -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A B : Type u} [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
open Filter

variable {Z : Type u} [AddCommGroup Z] [Module k Z]

def delta (D E : A →ₗ[k] Module.End k Z) :
    Module.End k Z →ₗ[k] A →ₗ[k] Module.End k Z where
  toFun F := ((LinearMap.llcomp k Z Z Z F).comp D) - (LinearMap.lcomp k Z F).comp E
  map_add' F G := by
    ext a z
    change (F + G) (D a z) - E a ((F + G) z) = (F (D a z) - E a (F z)) + (G (D a z) - E a (G z))
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add]
    abel
  map_smul' c F := by
    ext a z
    change c • F (D a z) - E a (c • F z) = c • (F (D a z) - E a (F z))
    rw [map_smul,smul_sub]

theorem delta_apply (D E : A →ₗ[k] Module.End k Z) (F : Module.End k Z) (a : A) (z : Z) :
    delta D E F a z = F (D a z) - E a (F z) := rfl

theorem delta_line (D H : A →ₗ[k] Module.End k Z) (s t : k) :
    delta (D + s • H) (D + t • H) =
      delta D D + s • delta H 0 + t • delta 0 H := by
  ext F a z
  simp only [LinearMap.add_apply,LinearMap.smul_apply,delta_apply,LinearMap.zero_apply,
    map_add,map_smul,map_zero,smul_sub,smul_zero]
  abel

variable [Module.Finite k Z]

theorem rank_iso (D E : A →ₗ[k] Module.End k Z) (e : Z ≃ₗ[k] Z)
    (he : ∀ a z, e (D a z) = E a (e z)) :
    finrank k (range (delta D E)) ≤ finrank k (range (delta D D)) := by
  let U := ker (delta D D)
  let L : U →ₗ[k] Module.End k Z := (LinearMap.llcomp k Z Z Z e.toLinearMap).comp U.subtype
  have mem (F : U) : L F ∈ ker (delta D E) := by
    apply LinearMap.mem_ker.mpr
    ext a z
    have h := sub_eq_zero.mp (show F.val (D a z) - D a (F.val z) = 0 from
      LinearMap.congr_fun (LinearMap.congr_fun (mem_ker.mp F.property) a) z)
    change e (F.val (D a z)) - E a (e (F.val z)) = 0
    rw [h,he,sub_self]
  have inj : Function.Injective (L.codRestrict _ mem) :=
    fun x y h ↦ Subtype.ext (LinearMap.ext fun z ↦ e.injective
      (LinearMap.congr_fun (congrArg Subtype.val h) z))
  have l := finrank_le_finrank_of_injective inj
  have a := finrank_range_add_finrank_ker (delta D E)
  have b := finrank_range_add_finrank_ker (delta D D)
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left l _).trans (a.trans b.symm).le)


theorem repeated [Infinite k] (no : ¬ InfiniteLayer k A) (D : k → A →ₐ[k] Module.End k Z) :
    ∃ e : ℕ ↪ k, ∀ i j, ∃ f : Z ≃ₗ[k] Z, ∀ a z, f (D (e i) a z) = D (e j) a (f z) := by
  let g := Infinite.natEmbedding k
  let X := fun _ : ℕ ↦ Z
  let m : ∀ i, Module A (X i) := fun i ↦ Module.compHom Z (D (g i)).toRingHom
  let t : ∀ i, @IsScalarTower k A (X i) _ (m i).toDistribMulAction.toMulAction.toSMul _ := fun i ↦
    @IsScalarTower.of_algebraMap_smul k A Z _ _ _ (m i).toDistribMulAction.toMulAction _ fun r x ↦ by
      change D (g i) (algebraMap k A r) x = r • x
      rw [AlgHom.commutes]
      rfl
  rcases @homogeneous A _ X (fun _ ↦ inferInstance) m with h|h
  · obtain ⟨e,he⟩ := h
    refine ⟨e.trans g,fun i j ↦ ?_⟩
    obtain ⟨f⟩ := he i j
    have hf (a : A) (z : Z) : f (D (g (e i)) a z) = D (g (e j)) a (f z) := f.map_smul a z
    let l : Z →ₗ[k] Z := {
      toFun := f
      map_add' := f.map_add
      map_smul' := fun c z ↦ by
        have hc := hf (algebraMap k A c) z
        rw [AlgHom.commutes,AlgHom.commutes] at hc
        exact hc }
    exact ⟨LinearEquiv.ofBijective l f.bijective,hf⟩
  · obtain ⟨e,he⟩ := h
    exact (no (layer_of_bounded ⟨finrank k Z,fun i ↦ X (e i),fun _ ↦ inferInstance,
      fun _ ↦ inferInstance,fun i ↦ m (e i),fun i ↦ t (e i),fun _ ↦ inferInstance,
      fun _ ↦ le_rfl,he⟩)).elim

theorem variation [Infinite k] (no : ¬ InfiniteLayer k A) (D H : A →ₗ[k] Module.End k Z)
    (line : ∀ t : k, ∃ f : A →ₐ[k] Module.End k Z, f.toLinearMap = D + t • H)
    (maximal : ∀ᶠ t : k in cofinite, finrank k (range (delta (D + t • H) (D + t • H))) ≤
      finrank k (range (delta D D))) :
    H ∈ range (delta D D) := by
  classical
  choose f hf using line
  obtain ⟨e,he⟩ := repeated no f
  have ev := e.injective.tendsto_cofinite.eventually maximal
  let good := {i | finrank k (range (delta (D + e i • H) (D + e i • H))) ≤
      finrank k (range (delta D D))}
  have : Infinite good := (show good.Infinite by simpa only [compl_compl] using
    (mem_cofinite.mp (show good ∈ cofinite from ev)).infinite_compl).to_subtype
  let g := Infinite.natEmbedding good
  let r := g.trans (Function.Embedding.subtype _)
  apply pencil_absorb (delta D D) (delta H 0) (delta 0 H) H (r.trans e)
  intro i j ne
  rw [← delta_line]
  obtain ⟨u,hu⟩ := he (r i) (r j)
  refine ⟨(rank_iso _ _ u ?_).trans (g i).property,?_⟩
  · change ∀ a z, u ((D + e (r i) • H) a z) = (D + e (r j) • H) a (u z)
    rw [← hf,← hf]
    exact hu
  · let s := (r.trans e) i
    let t := (r.trans e) j
    have nz : s - t ≠ 0 := sub_ne_zero.mpr ((r.trans e).injective.ne ne)
    have eq : delta (D + s • H) (D + t • H) LinearMap.id = (s-t) • H := by
      ext a z
      simp only [delta_apply,id_apply,LinearMap.add_apply,LinearMap.smul_apply,sub_smul,LinearMap.sub_apply]
      abel
    exact ⟨(s-t)⁻¹ • LinearMap.id,by rw [map_smul,eq,inv_smul_smul₀ nz]⟩


theorem open_orbit [Infinite k] (no : ¬ InfiniteLayer k A)
    (P : Set (A →ₗ[k] Module.End k Z)) (hP : P.Nonempty)
    (S : Submodule k (A →ₗ[k] Module.End k Z))
    (line : ∀ D ∈ P, ∀ H ∈ S, ∀ t : k, ∃ f : A →ₐ[k] Module.End k Z, f.toLinearMap = D + t • H)
    (good : ∀ D ∈ P, ∀ H ∈ S, ∀ᶠ t : k in cofinite, D + t • H ∈ P) :
    ∃ D ∈ P, S ≤ range (delta D D) := by
  classical
  let r := fun D : A →ₗ[k] Module.End k Z ↦ finrank k (range (delta D D))
  let p := fun d ↦ ∃ D ∈ P, r D = d
  let d := finrank k (Module.End k Z)
  have mx : p (Nat.findGreatest p d) :=
    let ⟨D,h⟩ := hP
    Nat.findGreatest_spec (m := r D) (finrank_range_le _) ⟨D,h,rfl⟩
  obtain ⟨D,hD,e⟩ := mx
  exact ⟨D,hD,fun H hH ↦ variation no D H (line D hD H hH)
    ((good D hD H hH).mono fun t ht ↦ (Nat.le_findGreatest (P := p) (n := d)
      (finrank_range_le _) ⟨_,ht,rfl⟩).trans e.ge)⟩

end LiftingProblem.BT3.FinitePart
