module

public import LiftingProblem.BT3SepGerm

/-! # H. No fixed finite module contains the entire layer as summands -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Parameter
open Module LinearMap Matrix Filter TensorProduct
universe u
variable {k S A X Y n m J : Type u} [Field k] [Field S] [Algebra k S]
  [Ring A] [Algebra k A] [Fintype n] [DecidableEq n] [Fintype m] [Fintype J]
  [AddCommGroup X] [Module S X] [Module (S ⊗[k] A) X] [IsScalarTower S (S ⊗[k] A) X]
  [AddCommGroup Y] [Module S Y] [Module (S ⊗[k] A) Y] [IsScalarTower S (S ⊗[k] A) Y]

def rep (k A : Type u) [Field k] [Algebra k S] [Ring A] [Algebra k A]
    [Module (S ⊗[k] A) X] [IsScalarTower S (S ⊗[k] A) X] (b : Basis n S X) :
    A →ₐ[k] Matrix n n S :=
  (((toMatrixAlgEquiv b).toAlgHom.comp (Algebra.lsmul S S X (A := S ⊗[k] A))).restrictScalars k).comp
    Algebra.TensorProduct.includeRight

theorem act (b : Basis n S X) (a : A) (x : X) :
    rep k A b a *ᵥ b.equivFun x = b.equivFun (((1 : S) ⊗ₜ[k] a) • x) :=
  toMatrix_mulVec_repr b b (Algebra.lsmul S S X (A := S ⊗[k] A) ((1 : S) ⊗ₜ[k] a)) x

def transport (b : Basis n S X) (c : Basis n S Y) (F : Matrix n n S)
    (h : ∀ a, F * rep k A b a = rep k A c a * F) : X →ₗ[S ⊗[k] A] Y :=
  let t := c.equivFun.symm.toLinearMap.comp (F.mulVecLin.comp b.equivFun.toLinearMap)
  have e (x : X) : c.equivFun (t x) = F *ᵥ b.equivFun x := c.equivFun.apply_symm_apply _
  have ha (a : A) (x : X) : t (((1 : S) ⊗ₜ[k] a) • x) = ((1 : S) ⊗ₜ[k] a) • t x :=
    c.equivFun.injective (by rw [e,← act,← act,e,mulVec_mulVec,h,mulVec_mulVec])
  { toFun := t
    map_add' := map_add t
    map_smul' := fun a x ↦ TensorProduct.inductionOn
      (motive := fun a : S ⊗[k] A ↦ t (a • x) = a • t x) a
      (fun r z ↦ by
        rw [show r ⊗ₜ[k] z = r • ((1 : S) ⊗ₜ[k] z) from by rw [smul_tmul',smul_eq_mul,mul_one],
          smul_assoc r _ x,smul_assoc r _ (t x),map_smul,ha])
      (fun _ _ h₁ h₂ ↦ by rw [add_smul,add_smul,map_add,h₁,h₂]) }

theorem coord_transport (b : Basis n S X) (c : Basis n S Y) (F : Matrix n n S)
    (h : ∀ a, F * rep k A b a = rep k A c a * F) (x : X) :
    c.equivFun (transport b c F h x) = F *ᵥ b.equivFun x :=
  c.equivFun.apply_symm_apply _

theorem intertwine_basis (b : Basis J k A) {M : A →ₐ[k] Matrix n n S}
    [DecidableEq m] {N : A →ₐ[k] Matrix m m S}
    (F : Matrix m n S) (h : ∀ j, F * M (b j) = N (b j) * F) :
    ∀ a, F * M a = N a * F := fun a ↦ by
  rw [← b.sum_equivFun a,map_sum,map_sum,Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul,map_smul,Matrix.mul_smul,Matrix.smul_mul,h]

variable {I : Type*} {Z : I → Type u} [∀ i, AddCommGroup (Z i)] [∀ i, Module S (Z i)]
  [∀ i, Module (S ⊗[k] A) (Z i)] [∀ i, IsScalarTower S (S ⊗[k] A) (Z i)]
  [∀ i, Module.Finite S (Z i)]

def retract (M : J → Matrix n n S) (N : J → Matrix m m S) : Prop :=
  ∃ (P : Matrix m n S) (Q : Matrix n m S), Q * P = 1 ∧
    (∀ r, P * M r = N r * P) ∧ (∀ r, Q * N r = M r * Q)

theorem summands_finite (b : Basis J k A) (d : ∀ i, Basis n S (Z i))
    (ind : ∀ i, Indecomposable (S ⊗[k] A) (Z i))
    (dist : ∀ i j, i ≠ j → ¬ Nonempty (Z i ≃ₗ[S ⊗[k] A] Z j))
    (N : J → Matrix m m S)
    (r : ∀ i, retract (fun a ↦ rep k A (d i) (b a)) N) : Finite I := by
  classical
  choose P Q inv hp hq using r
  let T := fun i ↦ P i * Q i
  have hom (i j : I) : ∀ a, Q j * P i * rep k A (d i) a = rep k A (d j) a * (Q j * P i) :=
    intertwine_basis b _ (fun l ↦ by rw [Matrix.mul_assoc,hp,← Matrix.mul_assoc,hq,Matrix.mul_assoc])
  have li : LinearIndependent S T := by
    refine linearIndependent_iff'.mpr fun s f h i hi ↦ ?_
    have := (ind i).1
    have := Module.Finite.of_restrictScalars_finite S (Module.End (S ⊗[k] A) (Z i)) (Z i)
    have : IsArtinian (S ⊗[k] A) (Z i) := isArtinian_of_tower S inferInstance
    have : IsNoetherian (S ⊗[k] A) (Z i) := isNoetherian_of_tower S inferInstance
    let W := (radicalImage (S ⊗[k] A) (Z i)).restrictScalars S
    have hw : W ≠ ⊤ := fun e ↦ radicalImage_ne_top
      ((Submodule.restrictScalars_eq_top_iff S _ _).mp e)
    obtain ⟨l,nl,hl⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hw)
    obtain ⟨x,hx⟩ := show ∃ x, l x ≠ 0 from Classical.byContradiction fun nh ↦
      nl (LinearMap.ext fun x ↦ Classical.byContradiction fun hx ↦ nh ⟨x,hx⟩)
    let ev := fun D : Matrix m m S ↦ l ((d i).equivFun.symm ((Q i * D * P i) *ᵥ (d i).equivFun x))
    have vanish (j : I) (hne : j ≠ i) : ev (T j) = 0 :=
      let u := transport _ _ _ (hom i j)
      let v := transport _ _ _ (hom j i)
      have eq : (d i).equivFun (v (u x)) = (Q i * T j * P i) *ᵥ (d i).equivFun x := by
        simp only [v,u,coord_transport,mulVec_mulVec,T,Matrix.mul_assoc]
      have he : l (v (u x)) = 0 :=
        hl (Descent.cross (ind i) (ind j) (dist i j (Ne.symm hne)) u v x)
      show l _ = 0 from by rw [← eq,LinearEquiv.symm_apply_apply]; exact he
    have self : ev (T i) = l x := by
      simp only [ev,T,← Matrix.mul_assoc,inv,Matrix.one_mul,one_mulVec,LinearEquiv.symm_apply_apply]
    have hz : ∑ j ∈ s, f j • ev (T j) = 0 := by
      simpa only [ev,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.sum_mulVec,Matrix.smul_mulVec,map_sum,map_smul,Matrix.mul_zero,Matrix.zero_mul,
        zero_mulVec,map_zero] using congrArg ev h
    rw [Finset.sum_eq_single_of_mem i hi (fun j _ hj ↦ by rw [vanish j hj,smul_zero]),self,
      smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_right hx
  exact li.finite

/-- A common matrix size and a fixed finite basis for all elements of a layer. -/
theorem layer_matrices [Module.Finite k A] (b : Basis J k A)
    (h : InfiniteLayer S (S ⊗[k] A)) :
    ∃ (n : Type u) (_ : Fintype n) (_ : DecidableEq n)
      (M : ℕ → A →ₐ[k] Matrix n n S),
      ∀ (m : Type u) [Fintype m] (N : J → Matrix m m S),
        Set.Finite {i | retract (fun a ↦ M i (b a)) N} := by
  classical
  obtain ⟨r,Z,_,_,_,_,fin,dim,ind,ne⟩ := h
  have : ∀ j, Module.Finite S (Z j) := fin
  let n := ULift.{u} (Fin r)
  let d := fun j ↦ (Module.finBasis S (Z j)).reindex
    ((finCongr (dim j)).trans (Equiv.ulift : n ≃ Fin r).symm)
  refine ⟨n,_,_,fun i ↦ rep k A (d i),fun m _ N ↦ ?_⟩
  let T := {i | retract (fun a ↦ rep k A (d i) (b a)) N}
  exact summands_finite (I := T) (Z := fun i ↦ Z i.val) b (fun i ↦ d i.val)
    (fun i ↦ ind i.val) (fun i j hij ↦ ne i.val j.val (fun e ↦ hij (Subtype.ext e)))
    N (fun i ↦ i.property)

end LiftingProblem.BT3.Parameter
