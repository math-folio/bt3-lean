module
public import LiftingProblem.BT3FiberProblem

/-! # B. Dimension obstruction for two commuting actions -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Subspace

variable {V R S : Type u} [AddCommGroup V] [Module k V]
  [Ring R] [Ring S] [Algebra k R] [Algebra k S]

structure Actions (k R S V : Type u) [Field k] [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    [AddCommGroup V] [Module k V] where
  left : R →ₐ[k] Module.End k V
  right : S →ₐ[k] Module.End k V
  commute : ∀ a b, Commute (left a) (right b)

namespace Actions
variable (d : Actions k R S V)

/-- It suffices to express one tuple as a linear combination of the other
after an invertible change on the left. No inverse on the right is needed. -/
def Orbits : Prop := ∀ x : ℕ → V, ∃ e : ℕ ↪ ℕ, ∀ i j,
  ∃ (a : Rˣ) (b : S), d.left a.val (x (e j)) = d.right b (x (e i))

def diff (x y : V) : (R × S) →ₗ[k] V where
  toFun p := d.left p.1 x - d.right p.2 y
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,LinearMap.add_apply]
    abel
  map_smul' t p := by simp [smul_sub]

theorem line (x y : V) (t u : k) :
    d.diff (x + t • y) (x + u • y) =
    d.diff x x + t • d.diff y 0 + u • d.diff 0 y := by
  apply LinearMap.ext
  intro z
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,map_zero,smul_sub,smul_zero]
  abel

variable [Module.Finite k R] [Module.Finite k S]
theorem mixed {x y : V} (a : Rˣ) (b : S) (eq : d.left a.val y = d.right b x) :
    finrank k (range (d.diff x y)) ≤ finrank k (range (d.diff x x)) := by
  apply le_trans _ (Submodule.finrank_map_le (d.left (↑a⁻¹)) _)
  apply Submodule.finrank_mono
  rintro _ ⟨⟨r,s⟩,rfl⟩
  let z := (a.val * r,s * b)
  refine ⟨_,mem_range_self (d.diff x x) z,?_⟩
  have l : d.left (↑a⁻¹) (d.left z.1 x) = d.left r x := by
    change (d.left (↑a⁻¹) * d.left (a.val * r)) x = _
    rw [← map_mul,Units.inv_mul_cancel_left]
  have u : d.left (↑a⁻¹) (d.right z.2 x) = d.right s y := by
    change d.left (↑a⁻¹) (d.right (s * b) x) = _
    rw [map_mul,mul_apply_eq_comp,← eq]
    change (d.left (↑a⁻¹) * d.right s * d.left a.val) y = _
    rw [(d.commute _ _).eq,mul_assoc,← map_mul,Units.inv_mul,map_one,mul_one]
  exact (map_sub (d.left (↑a⁻¹)) _ _).trans (congrArg₂ (· - ·) l u)

theorem surjective [Infinite k] (h : d.Orbits) : ∃ x, Surjective (d.diff x x) := by
  classical
  let r := fun x ↦ finrank k (range (d.diff x x))
  let q := fun n ↦ ∃ x, r x = n
  let N := finrank k (R × S)
  have m : q (Nat.findGreatest q N) :=
    Nat.findGreatest_spec (m := r 0) (finrank_range_le _) ⟨0,rfl⟩
  obtain ⟨x,hx⟩ := m
  have mx (z) : r z ≤ r x :=
    (Nat.le_findGreatest (P := q) (n := N) (finrank_range_le _) ⟨z,rfl⟩).trans hx.ge
  refine ⟨x,fun y ↦ ?_⟩
  let f := Infinite.natEmbedding k
  obtain ⟨e,he⟩ := h (fun i ↦ x + f i • y)
  apply pencil_absorb _ (d.diff y 0) (d.diff 0 y) _ (e.trans f)
  intro i j n
  rw [← line]
  obtain ⟨a,b,eq⟩ := he i j
  refine ⟨(d.mixed a b eq).trans (mx _),?_⟩
  let s := (e.trans f) i
  let t := (e.trans f) j
  have nz := sub_ne_zero.mpr ((e.trans f).injective.ne n)
  have r : d.diff (x + s • y) (x + t • y) (1,1) = (s-t) • y := by
    change d.left 1 _ - d.right 1 _ = _
    rw [map_one,map_one,sub_smul]
    change x + s • y - (x + t • y) = _
    abel
  exact ⟨(s-t)⁻¹ • (1,1),by rw [map_smul,r,inv_smul_smul₀ nz]⟩

theorem dimension [Infinite k] [Nontrivial R] (h : d.Orbits) :
    finrank k V < finrank k R + finrank k S := by
  obtain ⟨x,hx⟩ := d.surjective h
  let g := d.diff x x
  have m : ((1,1) : R × S) ∈ ker g := by
    apply mem_ker.mpr
    change d.left 1 x - d.right 1 x = 0
    rw [map_one,map_one,sub_self]
  have n : ker g ≠ ⊥ := fun z ↦ one_ne_zero (α := R)
    (congrArg Prod.fst ((Submodule.mem_bot _).mp (z ▸ m)))
  have a := g.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (show Surjective g from hx),finrank_top,finrank_prod] at a
  exact (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp n))).trans_eq a

end Actions
end Subspace
end LiftingProblem.BT3.FinitePart
