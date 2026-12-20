module
public import LiftingProblem.BT3ExtensionGenerate

/-! # A4. Realizing a prescribed subfunctor by one bounded middle term -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def Coordinates (f : Cycle Y X) (e : Z.V ≃ₗ[k] Y.V × X.V) :=
  ∀ a : A, ∀ z, e (a • z) = (a • (e z).1,a • (e z).2 + f.val a (e z).1)

theorem make (f : Cycle Y X) : ∃ (Z : Obj k A) (e : Z.V ≃ₗ[k] Y.V × X.V), Coordinates f e := by
  let V := Y.V × X.V
  let ρ : A →+* Module.End k V := {
    toFun := fun a ↦ {
      toFun := fun z ↦ (a • z.1, a • z.2 + f.val a z.1)
      map_add' := fun x y ↦ by
        change (a • (x.1 + y.1),a • (x.2+y.2) + f.val a (x.1+y.1)) = _
        rw [smul_add,smul_add,map_add]
        exact Prod.ext rfl (add_add_add_comm _ _ _ _)
      map_smul' := fun c z ↦ by
        change (a • c • z.1,a • c • z.2 + f.val a (c • z.1)) = (c • a • z.1,c • (a • z.2 + f.val a z.1))
        rw [map_smul,smul_comm a c,smul_comm a c,smul_add] }
    map_one' := LinearMap.ext fun z ↦ by
      have e := f.property 1 1 z.1
      rw [one_mul,one_smul,one_smul] at e
      have eq := add_left_cancel ((add_zero _).trans e)
      change ((1 : A) • z.1,(1 : A) • z.2 + f.val 1 z.1) = z
      rw [one_smul,one_smul,← eq,add_zero]
    map_mul' := fun a b ↦ LinearMap.ext fun z ↦ by
      change ((a*b) • z.1,(a*b) • z.2 + f.val (a*b) z.1) =
        (a • b • z.1,a • (b • z.2 + f.val b z.1) + f.val a (b • z.1))
      rw [mul_smul,mul_smul,f.property,smul_add,add_assoc]
    map_zero' := LinearMap.ext fun z ↦ by
      change ((0 : A) • z.1,(0 : A) • z.2 + f.val 0 z.1) = _
      rw [zero_smul,zero_smul,map_zero,LinearMap.zero_apply,add_zero]
      rfl
    map_add' := fun a b ↦ LinearMap.ext fun z ↦ by
      change ((a+b) • z.1,(a+b) • z.2 + f.val (a+b) z.1) =
        (a • z.1,a • z.2 + f.val a z.1) + (b • z.1,b • z.2 + f.val b z.1)
      rw [add_smul,add_smul,map_add,LinearMap.add_apply]
      exact Prod.ext rfl (add_add_add_comm _ _ _ _) }
  let ma : Module A V := Module.compHom V ρ
  let : SMul A V := ma.toDistribMulAction.toMulAction.toSMul
  have rule (a : A) (z : V) : a • z = (a • z.1,a • z.2 + f.val a z.1) := rfl
  have tower : IsScalarTower k A V := @IsScalarTower.of_algebraMap_smul k A V _ _ _ ma.toDistribMulAction.toMulAction _ fun c z ↦ by
    have e := f.property 1 1 z.1
    rw [one_mul,one_smul,one_smul] at e
    have eq := add_left_cancel ((add_zero _).trans e)
    have ec : f.val (algebraMap k A c) z.1 = 0 := by
      rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,← eq,smul_zero]
    rw [rule,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul,ec,add_zero]
    rfl
  let Z : Obj k A := { V := V, modA := ma, tower := tower }
  exact ⟨Z,LinearEquiv.refl k V,rule⟩

variable {f : Cycle Y X} {e : Z.V ≃ₗ[k] Y.V × X.V}

def embed (r : Coordinates f e) : X.V →ₗ[A] Z.V where
  toFun x := e.symm (0,x)
  map_add' x y := by
    apply e.injective
    rw [map_add,e.apply_symm_apply,e.apply_symm_apply,e.apply_symm_apply]
    exact Prod.ext (zero_add _).symm rfl
  map_smul' a x := by
    apply e.injective
    rw [e.apply_symm_apply,r,e.apply_symm_apply,map_zero,smul_zero,add_zero]
    rfl

theorem coord (r : Coordinates f e) (x) : e (embed r x) = (0,x) := e.apply_symm_apply _

theorem embed_injective (r : Coordinates f e) : Injective (embed r) :=
  fun _ _ l ↦ congrArg Prod.snd (e.symm.injective l)

def upper (r : Coordinates f e) : Z.V →ₗ[A] Y.V where
  toFun z := (e z).1
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [r]; rfl

theorem embed_range (r : Coordinates f e) : range (embed r) = ker (upper r) := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_ker.mpr (congrArg Prod.fst (coord r x))
  · intro m
    exact ⟨(e z).2,e.injective ((coord _ _).trans (Prod.ext (mem_ker.mp m).symm rfl))⟩

theorem realizes (r : Coordinates f e) : f ∈ space (embed r) Y := by
  refine ⟨e.symm.toLinearMap.comp (LinearMap.inl k Y.V X.V),fun a y ↦ e.injective ?_⟩
  change e (embed r (f.val a y)) = e (a • e.symm (y,0) - e.symm (a • y,0))
  rw [coord,map_sub,r,e.apply_symm_apply,e.apply_symm_apply,smul_zero,zero_add]
  exact Prod.ext (sub_self _).symm (sub_zero _).symm

theorem contained (r : Coordinates f e) {F : Family W X} (m : Y ∈ W) (a : f ∈ F.spaces Y)
    (t : T ∈ W) : space (embed r) T ≤ F.spaces T := by
  rintro c ⟨l,h⟩
  have eq (b x) : (0,c.val b x) =
      (b • (e (l x)).1,b • (e (l x)).2 + f.val b (e (l x)).1) - e (l (b • x)) := by
    rw [← coord r,h,map_sub,r]
  let p : T.V →ₗ[A] Y.V := {
    toFun := fun x ↦ (e (l x)).1
    map_add' := fun x y ↦ by rw [map_add,map_add]; rfl
    map_smul' := fun b x ↦ (sub_eq_zero.mp (congrArg Prod.fst (eq b x)).symm).symm }
  have cob : c - Obj.pull Y T X p f ∈ coboundaries T X := by
    refine ⟨(LinearMap.snd k Y.V X.V).comp (e.toLinearMap.comp l),fun b x ↦ ?_⟩
    change c.val b x - f.val b (e (l x)).1 = b • (e (l x)).2 - (e (l (b • x))).2
    have v : c.val b x = b • (e (l x)).2 + f.val b (e (l x)).1 - (e (l (b • x))).2 :=
      congrArg Prod.snd (eq b x)
    rw [v]
    abel
  have add := (F.spaces T).add_mem (F.lower T t cob) (F.pull t m p f a)
  exact (congrArg (fun z ↦ z ∈ F.spaces T) (sub_add_cancel c (Obj.pull Y T X p f))).mp add

theorem realize [Module.Finite k A] (w : Wide W) (fin : ¬ InfiniteType W) (X : Obj k A) :
    ∃ N : ℕ, ∀ F : Family W X, ∃ (Z : Obj k A) (i : X.V →ₗ[A] Z.V),
      Injective i ∧ Z.quot (range i) ∈ W ∧ Z.dim ≤ N ∧
        ∀ T ∈ W, F.spaces T = space i T := by
  obtain ⟨G,m,g⟩ := test_object w fin
  refine ⟨finrank k (Cycle G X) * G.dim + X.dim,fun F ↦ ?_⟩
  obtain ⟨Y,y,f,a,l,d⟩ := generate w m F
  obtain ⟨Z,e,r⟩ := make f
  refine ⟨Z,embed r,embed_injective r,?_,?_,fun T t ↦ le_antisymm ?_ (contained r y a t)⟩
  · have sur : Surjective (upper r) := fun y ↦ ⟨e.symm (y,0),congrArg Prod.fst (e.apply_symm_apply _)⟩
    rw [embed_range]
    exact w.iso y ((upper r).quotKerEquivOfSurjective sur).symm
  · exact e.finrank_eq.le.trans (finrank_prod.le.trans (Nat.add_le_add_right l _))
  · apply test_le w m g (F := F) (L := image W (embed r)) _ t
    intro c hc
    obtain ⟨p,hp⟩ := d c hc
    exact hp ▸ (image W (embed r)).pull m y p f (realizes r)

end Extension
end LiftingProblem.BT3.FinitePart
