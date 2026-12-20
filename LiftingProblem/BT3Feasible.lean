module
public import LiftingProblem.BT3Pair

/-! # A1. Which pairs occur as the ends of an extension? -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

variable {I : Ideal A} {P Q : Ends k A}

namespace Ends

def profile (I : Ideal A) (Z : Obj k A) : Ends k A where
  X := { V := Upper I Z.V, fin := Module.Finite.of_surjective (project k I Z.V) (lower I Z.V).mkQ_surjective }
  Y := { V := lower I Z.V, fin := inferInstanceAs (Module.Finite k ((lower I Z.V).restrictScalars k)) }

theorem profile_size (I : Ideal A) (Z : Obj k A) : (profile I Z).size = Z.dim :=
  ((lower I Z.V).restrictScalars k).finrank_quotient_add_finrank

def Killed (I : Ideal A) (X : Obj k A) := ∀ a ∈ I, ∀ x : X.V, a • x = 0

def Generates (I : Ideal A) (P : Ends k A) (f : cycles k A P.X.V P.Y.V) :=
  ∀ U : Submodule k P.Y.V, (∀ a ∈ I, ∀ x, f.val a x ∈ U) → ∀ y, y ∈ U

def Feasible (I : Ideal A) (P : Ends k A) : Prop :=
  Killed I P.X ∧ Killed I P.Y ∧ ∃ f, Generates I P f

theorem feasible_profile (h : Last I) (Z : Obj k A) : Feasible I (profile I Z) := by
  obtain ⟨t⟩ := exists_splitting (Z := Z.V) k I
  refine ⟨fun _ ha ↦ killed_quotient (Z := Z.V) I ha,
    fun _ ha y ↦ Subtype.ext (h.kills (h.2.1 ha) y.property),⟨t.cocycle,t.leibniz⟩,?_⟩
  intro U hu y
  have le : (⊤ : Submodule k (lower I Z.V)) ≤ U :=
    (t.generates h).ge.trans (Submodule.span_le.mpr fun _ ⟨⟨a,x⟩,e⟩ ↦ e ▸ hu a.val a.property x)
  exact le Submodule.mem_top

theorem realize_blocks (hx : Killed I P.X) {f : cycles k A P.X.V P.Y.V} (hf : Generates I P f)
    (Z : Obj k A) (v : Z.V ≃ₗ[k] P.X.V × P.Y.V)
    (rule : ∀ a z, v (a • z) = (a • (v z).1, a • (v z).2 + f.val a (v z).1)) :
    Iso (profile I Z) P := by
  let p : Z.V →ₗ[A] P.X.V := {
    toFun := fun z ↦ (v z).1
    map_add' := fun _ _ ↦ by rw [map_add]; rfl
    map_smul' := fun a z ↦ by rw [rule]; rfl }
  let j := v.symm.toLinearMap.comp (LinearMap.inr k P.X.V P.Y.V)
  have vj (y) : v (j y) = (0,y) := v.apply_symm_apply _
  have mem (y) : j y ∈ lower I Z.V := by
    apply hf (Submodule.comap j ((lower I Z.V).restrictScalars k)) _ y
    intro a ha x
    have e : j (f.val a x) = a • v.symm (x,0) := by
      apply v.injective
      rw [vj,rule,v.apply_symm_apply]
      simp only [hx a ha,smul_zero,zero_add]
    exact Submodule.mem_comap.mpr (e.symm ▸ lower_mem ha _)
  have eq : lower I Z.V = ker p := by
    refine le_antisymm (Submodule.smul_le.mpr fun a ha z _ ↦ LinearMap.mem_ker.mpr
      ((map_smul p a z).trans (hx a ha _))) fun z hz ↦ ?_
    have e : j (v z).2 = z := v.injective ((vj _).trans
      (Prod.ext (show (0 : P.X.V) = (v z).1 from (LinearMap.mem_ker.mp hz).symm) rfl))
    exact e ▸ mem _
  have s : Function.Surjective p := fun x ↦ ⟨v.symm (x,0),congrArg Prod.fst (v.apply_symm_apply _)⟩
  let q : lower I Z.V →ₗ[A] P.Y.V := {
    toFun := fun y ↦ (v y.val).2
    map_add' := fun _ _ ↦ by rw [Submodule.coe_add,map_add]; rfl
    map_smul' := fun a y ↦ by
      have z : (v y.val).1 = 0 := LinearMap.mem_ker.mp (eq.le y.property)
      rw [Submodule.coe_smul_of_tower,rule]
      simp only [z,map_zero,add_zero,RingHom.id_apply] }
  have inj : Function.Injective q := fun x y h ↦ Subtype.ext (v.injective (Prod.ext
    ((LinearMap.mem_ker.mp (eq.le x.property)).trans
      (LinearMap.mem_ker.mp (eq.le y.property)).symm) h))
  exact ⟨⟨((lower I Z.V).quotEquivOfEq _ eq).trans (p.quotKerEquivOfSurjective s)⟩,
    ⟨LinearEquiv.ofBijective q ⟨inj,fun y ↦ ⟨⟨_,mem y⟩,congrArg Prod.snd (vj y)⟩⟩⟩⟩

theorem realize_feasible (h : Feasible I P) : ∃ Z : Obj k A, Iso (profile I Z) P := by
  obtain ⟨hx,hy,f,hf⟩ := h
  let V := P.X.V × P.Y.V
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
  exact ⟨Z,realize_blocks hx hf Z (LinearEquiv.refl k V) rule⟩


theorem Feasible.positive (h : Feasible I P) (pos : Positive k I) (ne : P.size ≠ 0) :
    0 < P.pairing P :=
  let ⟨Z,e⟩ := realize_feasible h
  have : Nontrivial Z.V := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero
    (fun m ↦ ne (e.size_eq.symm.trans ((profile_size _ _).trans m))))
  (e.pairing_eq e) ▸ (show 0 < (profile I Z).pairing (profile I Z) from pos Z.V)

theorem Feasible.sum (h : Feasible I P) (g : Feasible I Q) : Feasible I (P.sum Q) := by
  obtain ⟨px,py,f,hf⟩ := h
  obtain ⟨qx,qy,d,hd⟩ := g
  let T := P.sum Q
  let c := Obj.push T.X P.Y T.Y (LinearMap.inl _ _ _)
      (Obj.pull P.X T.X P.Y (LinearMap.fst _ _ _) f) +
    Obj.push T.X Q.Y T.Y (LinearMap.inr _ _ _) (Obj.pull Q.X T.X Q.Y (LinearMap.snd _ _ _) d)
  refine ⟨fun a ha x ↦ Prod.ext (px a ha x.1) (qx a ha x.2),
    fun a ha y ↦ Prod.ext (py a ha y.1) (qy a ha y.2),c,?_⟩
  intro U hu y
  have formula (a : A) (x : P.X.V) (z : Q.X.V) : c.val a (x,z) = (f.val a x,d.val a z) :=
    Prod.ext (add_zero _) (zero_add _)
  have l : (y.1,(0 : Q.Y.V)) ∈ U := by
    apply hf (U.comap (LinearMap.inl k P.Y.V Q.Y.V)) _ y.1
    intro a ha x
    have h := hu a ha (x,0)
    rw [formula,map_zero] at h
    exact h
  have r : ((0 : P.Y.V),y.2) ∈ U := by
    apply hd (U.comap (LinearMap.inr k P.Y.V Q.Y.V)) _ y.2
    intro a ha x
    have h := hu a ha (0,x)
    rw [formula,map_zero] at h
    exact h
  exact (show (y.1,(0 : Q.Y.V)) + ((0 : P.Y.V),y.2) = y from
    Prod.ext (add_zero _) (zero_add _)) ▸ U.add_mem l r

end Ends
end LiftingProblem.BT3.FinitePart
