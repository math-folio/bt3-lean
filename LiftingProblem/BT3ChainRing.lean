module
public import LiftingProblem.BT3RadBound

/-! # A3. One-sided generation of the radical and comparability on the other side -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

namespace Chain
variable {R : Type u} [Ring R] {r : R}
variable (k) [Algebra k R] [Module.Finite k R]
include k

theorem nil (u : ∀ x : R, IsUnit (1 - r*x)) : IsNilpotent r := by
  classical
  let d := fun n : ℕ ↦ finrank k (range (mulLeft k (r^n)))
  have ex : ∃ m, ∃ n, d n = m := ⟨_,0,rfl⟩
  obtain ⟨n,e⟩ := Nat.find_spec ex
  have le : range (mulLeft k (r^(n+1))) ≤ range (mulLeft k (r^n)) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨r*x,by rw [mulLeft_apply,mulLeft_apply,pow_succ,mul_assoc]⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (e.le.trans (Nat.find_min' ex ⟨n+1,rfl⟩))
  have m : r^n ∈ range (mulLeft k (r^(n+1))) := eq.symm ▸
    (show r^n ∈ range (mulLeft k (r^n)) from ⟨1,mul_one _⟩)
  obtain ⟨x,hx⟩ := m
  refine ⟨n,(u x).mul_left_eq_zero.mp ?_⟩
  rw [mul_sub,mul_one,← mul_assoc,← pow_succ]
  exact sub_eq_zero.mpr hx.symm

omit k in
theorem order_right (nilp : IsNilpotent r)
    (gen : ∀ x, ¬ IsUnit x → ∃ y, x = r*y) {x : R} (n : x ≠ 0) :
    ∃ i : ℕ, ∃ a : Rˣ, x = r^i * a.val := by
  obtain ⟨d,hd⟩ := nilp
  suffices ∀ j : ℕ, r^j = 0 → ∀ t : R, ∀ i : ℕ, x = r^i * t → i ≤ j →
      ∃ m : ℕ, ∃ a : Rˣ, x = r^m * a.val by
    exact this d hd x 0 (by simp) (Nat.zero_le _)
  intro j e t i ht l
  induction l using Nat.decreasingInduction generalizing t with
  | self => exact (n (by rw [ht,e,zero_mul])).elim
  | of_succ i _ ih =>
    by_cases m : IsUnit t
    · exact ⟨i,m.unit,ht⟩
    obtain ⟨y,hy⟩ := gen t m
    exact ih y (by rw [ht,hy,pow_succ,mul_assoc])

theorem both (nilp : IsNilpotent r) (rad : ∀ a : R, ¬ IsUnit (a*r))
    (gen : ∀ x, ¬ IsUnit x → ∃ y, x = r*y) :
    ∀ x, ¬ IsUnit x → ∃ y, x = y*r := by
  have le : range (mulRight k r) ≤ range (mulLeft k r) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := gen _ (rad a)
    exact ⟨b,hb.symm⟩
  have kerle : ker (mulRight k r) ≤ ker (mulLeft k r) := by
    intro x m
    have e : x*r = 0 := mem_ker.mp m
    apply mem_ker.mpr
    change r*x = 0
    by_cases z : x = 0
    · rw [z,mul_zero]
    obtain ⟨i,a,t⟩ := order_right nilp gen z
    obtain ⟨b,hb⟩ := gen _ (rad (↑a⁻¹))
    have v : x * (↑a⁻¹ * r) = 0 := by rw [hb,← mul_assoc,e,zero_mul]
    rw [t,← mul_assoc,Units.mul_inv_cancel_right,← pow_succ] at v
    rw [t,← mul_assoc,← pow_succ',v,zero_mul]
  have eq := Submodule.eq_of_le_of_finrank_le le (by
    have a := (mulRight k r).finrank_range_add_finrank_ker
    have b := (mulLeft k r).finrank_range_add_finrank_ker
    have l := Submodule.finrank_mono kerle
    omega)
  intro x n
  obtain ⟨y,hy⟩ := gen x n
  have m : x ∈ range (mulRight k r) := by rw [eq]; exact ⟨y,hy.symm⟩
  obtain ⟨z,hz⟩ := m
  exact ⟨z,hz.symm⟩

omit k in
theorem compare (nilp : IsNilpotent r) (gen : ∀ x, ¬ IsUnit x → ∃ y, x = y*r)
    (x y : R) : (∃ t, x = t*y) ∨ (∃ t, y = t*x) := by
  obtain ⟨n,e⟩ := nilp
  suffices ∀ i ≤ n, ∀ a b : R, x = a*r^i → y = b*r^i →
      (∃ t, x = t*y) ∨ (∃ t, y = t*x) from this 0 (Nat.zero_le _) x y (by simp) (by simp)
  intro i l
  induction l using Nat.decreasingInduction with
  | self =>
    intro a _ h _
    exact Or.inl ⟨0,by rw [h,e,mul_zero,zero_mul]⟩
  | of_succ i _ ih =>
    intro a b ha hb
    by_cases u : IsUnit a
    · exact Or.inr ⟨b * ↑u.unit⁻¹,by rw [ha,hb,← mul_assoc,show b * ↑u.unit⁻¹ * a = b from Units.inv_mul_cancel_right b u.unit]⟩
    by_cases v : IsUnit b
    · exact Or.inl ⟨a * ↑v.unit⁻¹,by rw [ha,hb,← mul_assoc,show a * ↑v.unit⁻¹ * b = a from Units.inv_mul_cancel_right a v.unit]⟩
    obtain ⟨a',ea⟩ := gen a u
    obtain ⟨b',eb⟩ := gen b v
    exact ih a' b' (by rw [ha,ea,pow_succ',mul_assoc]) (by rw [hb,eb,pow_succ',mul_assoc])

end Chain
end LiftingProblem.BT3.FinitePart
