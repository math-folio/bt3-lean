module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Simultaneous choice of marks, BT3 (22.2)
Work over an infinite algebraic extension, typically the algebraic closure.
Each relation has finite horizontal sections and admits a point over all
but finitely many second coordinates. No finite fibre condition in the other
direction is necessary: retain just one witness per relation and mark.
-/

@[expose] public section
namespace LiftingProblem.BT3

open Polynomial Set

variable {k L J : Type*} [Field k] [Field L] [Algebra k L]
    [Algebra.IsAlgebraic k L] [Infinite L] [Finite J]

private theorem roots_finite (L : Type*) [Field L] [Algebra k L] {p : k[X]} (hp : p ≠ 0) :
    {a : L | aeval a p = 0}.Finite :=
  (p.aroots L).finite_toSet.subset fun _ ha ↦ mem_aroots.mpr ⟨hp, ha⟩

/-- The avoidance set U can contain arbitrary extra points, including the
roots of all denominators. The two coordinates of a witness may coincide. -/
theorem choose_primes (R : J → L → L → Prop)
    (hrow : ∀ j x, {y | R j x y}.Finite)
    (hdom : ∀ j, {y | ¬ ∃ x, R j x y}.Finite)
    (n : ℕ) (U : Set L) (hU : U.Finite) :
    ∃ p : Fin n → k[X], Function.Injective p ∧
      (∀ i, (p i).Monic ∧ Irreducible (p i) ∧ ∀ x ∈ U, aeval x (p i) ≠ 0) ∧
      ∀ i j, ∃ x y, R j x y ∧ aeval y (p i) = 0 ∧ x ∉ U ∧
        ∀ l, l ≠ i → aeval x (p l) ≠ 0 :=
  match n with
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n+1 =>
    letI : Finite U := hU
    have roots := finite_iUnion (f := fun a : U ↦ {z : L | aeval z (minpoly k a.val) = 0})
      (fun a ↦ roots_finite L (minpoly.ne_zero (Algebra.IsIntegral.isIntegral a.val)))
    have blocked := hU.biUnion (t := fun a ↦ ⋃ j, {y | R j a y})
      (fun a _ ↦ finite_iUnion fun j ↦ hrow j a)
    ((roots.union blocked).union (finite_iUnion hdom)).exists_notMem.elim fun y hy ↦
      have hm : IsIntegral k y := Algebra.IsIntegral.isIntegral y
      let q := minpoly k y
      have hq : ∀ a ∈ U, aeval a q ≠ 0 := fun a ha h ↦
        have e := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hm) h (minpoly.monic hm)
        hy (.inl (.inl (mem_iUnion.mpr ⟨⟨a,ha⟩, show aeval y (minpoly k a) = 0 from
          e ▸ minpoly.aeval k y⟩)))
      have ex : ∀ j, ∃ x, R j x y := fun j ↦ Classical.byContradiction fun h ↦
        hy (.inr (mem_iUnion.mpr ⟨j, h⟩))
      let x := fun j ↦ (ex j).choose
      have hx : ∀ j, x j ∉ U := fun j h ↦
        hy (.inl (.inr (mem_biUnion h (mem_iUnion.mpr ⟨j, (ex j).choose_spec⟩))))
      let V := (U ∪ {a : L | aeval a q = 0}) ∪ range x
      have hv : V.Finite := (hU.union (roots_finite L (minpoly.ne_zero hm))).union (finite_range x)
      (choose_primes R hrow hdom n V hv).elim fun p hp ↦
        have hne : ∀ i, q ≠ p i := fun i he ↦
          (hp.2.1 i).2.2 y (.inl (.inr (minpoly.aeval k y))) (he ▸ minpoly.aeval k y)
        let v : Fin (n+1) → k[X] := Fin.cons q p
        ⟨v,
          fun i l ↦ Fin.cases (motive := fun i ↦ v i = v l → i = l)
            (Fin.cases (motive := fun l ↦ v 0 = v l → (0 : Fin (n+1)) = l)
              (fun _ ↦ rfl) (fun t h ↦ (hne t h).elim) l)
            (fun t ↦ Fin.cases
              (motive := fun l ↦ v t.succ = v l → t.succ = l)
              (fun h ↦ (hne t h.symm).elim) (fun _ h ↦ congrArg Fin.succ (hp.1 h)) l) i,
          Fin.cases ⟨minpoly.monic hm, minpoly.irreducible hm, hq⟩
            (fun i ↦ ⟨(hp.2.1 i).1, (hp.2.1 i).2.1, fun a ha ↦
              (hp.2.1 i).2.2 a (.inl (.inl ha))⟩),
          Fin.cases (fun j ↦ ⟨x j, y, (ex j).choose_spec, minpoly.aeval k y, hx j,
            Fin.cases (fun h ↦ (h rfl).elim) (fun l _ ↦ (hp.2.1 l).2.2 _ (.inr ⟨j,rfl⟩))⟩)
            (fun i j ↦ (hp.2.2 i j).elim fun a ha ↦ ha.elim fun b hb ↦
              ⟨a,b,hb.1,hb.2.1,fun h ↦ hb.2.2.1 (.inl (.inl h)),
                Fin.cases (fun _ h ↦ hb.2.2.1 (.inl (.inr h))) (fun l h ↦
                  hb.2.2.2 l (fun he ↦ h (congrArg Fin.succ he)))⟩)⟩

/-- (22.2) for the curves after extension to an algebraic closure.
The outer variable is x. The last geometric hypothesis excludes a vertical
line component x = a, even when the polynomial factors over L. -/
theorem curve_primes [IsAlgClosed L] (Q : J → L[X][X])
    (hdeg : ∀ j, 0 < (Q j).natDegree) (hline : ∀ j x, eval (C x) (Q j) ≠ 0)
    {c : k[X]} (hc : c ≠ 0) (n : ℕ) :
    ∃ p : Fin n → k[X], Function.Injective p ∧
      (∀ i, (p i).Monic ∧ Irreducible (p i) ∧
        ∀ x : L, aeval x c = 0 → aeval x (p i) ≠ 0) ∧
      ∀ i j, ∃ x y : L, eval y (eval (C x) (Q j)) = 0 ∧ aeval y (p i) = 0 ∧
        aeval x c ≠ 0 ∧ ∀ l, l ≠ i → aeval x (p l) ≠ 0 :=
  choose_primes (fun j x y ↦ eval y (eval (C x) (Q j)) = 0)
    (fun j x ↦ finite_setOfPred_isRoot (hline j x))
    (fun j ↦
      have hn : Q j ≠ 0 := fun h ↦ (hdeg j).ne (h ▸ natDegree_zero.symm)
      (finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr hn)).subset fun y hy ↦
        Classical.byContradiction fun h ↦
          have ht : ((Q j).map (evalRingHom y)).coeff (Q j).natDegree ≠ 0 := by
            rw [coeff_map, coeff_natDegree]
            exact h
          have hd := (hdeg j).trans_le (le_natDegree_of_ne_zero ht)
          (IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp hd).ne').elim fun x hx ↦
            hy ⟨x, (eval₂_at_apply (p := Q j) (evalRingHom y) (C x)).symm.trans
              ((congrArg (fun z ↦ eval₂ (evalRingHom y) z (Q j)) (eval_C (x := y) (a := x))).trans
                ((eval₂_eq_eval_map _).trans hx))⟩)
    n _ (roots_finite L hc)

end LiftingProblem.BT3
