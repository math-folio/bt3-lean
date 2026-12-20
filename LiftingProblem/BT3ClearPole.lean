module

public import LiftingProblem.BT3ClosedPoints
public import Mathlib.Tactic.Ring

/-! # Clearing only the denominators which are nonzero at a chosen point -/

@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.Marked

universe u
variable {k B Ω : Type u} [Field k] [CommRing B] [Field Ω] [Algebra k B] [Algebra k Ω]
  {H : Subalgebra k B} (f : H →ₐ[k] Ω)

/-- We only use this subalgebra for clearing identities. No evaluation map
on all of B, or even a choice of fraction presentation, is needed. -/
def clearAt : Subalgebra k B where
  carrier := {z | ∃ d n : H, f d ≠ 0 ∧ d.val * z = n.val}
  one_mem' := ⟨1,1, (map_one f).symm ▸ one_ne_zero, one_mul _⟩
  zero_mem' := ⟨1,0, (map_one f).symm ▸ one_ne_zero, mul_zero _⟩
  algebraMap_mem' a := ⟨1,⟨_,H.algebraMap_mem a⟩, (map_one f).symm ▸ one_ne_zero, one_mul _⟩
  mul_mem' := fun {a b} ⟨d,n,hd,ha⟩ ⟨e,m,he,hb⟩ ↦
    ⟨d*e,n*m, (map_mul f d e).symm ▸ mul_ne_zero hd he,
      (mul_mul_mul_comm d.val e.val a b).trans (congrArg₂ (· * ·) ha hb)⟩
  add_mem' := fun {a b} ⟨d,n,hd,ha⟩ ⟨e,m,he,hb⟩ ↦
    ⟨d*e,e*n+d*m,(map_mul f d e).symm ▸ mul_ne_zero hd he,
      (show (d.val * e.val) * (a+b) = e.val * (d.val*a) + d.val * (e.val*b) by ring).trans
        (congrArg₂ (· + ·) (congrArg (e.val * ·) ha) (congrArg (d.val * ·) hb))⟩

theorem clearAt_base : H ≤ clearAt f :=
  fun a h ↦ ⟨1,⟨a,h⟩,(map_one f).symm ▸ one_ne_zero,one_mul _⟩

theorem clearAt_inv {a : H} (h : f a ≠ 0) (z : B) (he : a.val * z = 1) :
    z ∈ clearAt f := ⟨a,1,h,he⟩

theorem proper_point {D : Type u} [CommRing D] [Algebra D B] (S : Subalgebra D B)
    (hs : ∀ z : S, z.val ∈ clearAt f) (I : Ideal B) (hi : ∀ a : H, a.val ∈ I → f a = 0)
    (p : S) (a : H) (ha : a.val = p.val) (hp : f a = 0) :
    ∃ M : Ideal S, M ≠ ⊤ ∧ p ∈ M ∧ ∀ z : S, z.val ∈ I → z ∈ M :=
  let J := I.comap S.val
  let M := J ⊔ Ideal.span {p}
  have hn : (1 : S) ∉ M := fun e ↦
    let ⟨w,hw,v,hv,eq⟩ := Submodule.mem_sup.mp e
    let ⟨z,hz⟩ := Ideal.mem_span_singleton'.mp hv
    let ⟨d,n,hd,he⟩ := hs z
    have hv' : w.val + z.val * p.val = 1 :=
      congrArg Subtype.val ((congrArg (w + ·) hz).trans eq)
    have hid : (d - n*a : H).val = d.val * w.val :=
      calc
        _ = d.val - (d.val * z.val) * p.val := congrArg₂ (· - ·) rfl
          (congrArg₂ (· * ·) he.symm ha)
        _ = d.val * (w.val + z.val * p.val) - (d.val * z.val) * p.val := by rw [hv', mul_one]
        _ = d.val * w.val := by ring
    have vanish := hi (d-n*a) (hid.symm ▸ I.mul_mem_left d.val (show w.val ∈ I from hw))
    hd (by simpa only [map_sub, map_mul, hp, mul_zero, sub_zero] using vanish)
  ⟨M,(Ideal.ne_top_iff_one M).mpr hn,Submodule.mem_sup_right
    (Ideal.subset_span (Set.mem_singleton _)),fun _ h ↦ Submodule.mem_sup_left h⟩

end LiftingProblem.BT3.Marked
