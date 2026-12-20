module
public import LiftingProblem.BT3ChainRing

/-! # A3. A generator for the radical of the endomorphism ring -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C D : Set (Obj k A)} {X Y S : Obj k A}
variable {P : Obj k A} {p : P.V →ₗ[A] S.V}
namespace Cover
variable (h : First C D) (s : LeastDiff D C S) (c : Cover (Wall C D) P S p)

include h s c
theorem onto_radical [Infinite k] (no : Discrete k A) :
    ∃ r : P.V →ₗ[A] ker p, Surjective r := by
  have w := h.wall_kernel s c.src c.tgt p
  rcases subsingleton_or_nontrivial (ker p) with z | n
  · exact ⟨0,fun y ↦ ⟨0,Subsingleton.elim _ _⟩⟩
  obtain ⟨q,sur,_,_⟩ := h.wall_epi s w n
  obtain ⟨r,hr⟩ := c.proj w c.tgt q sur p
  refine ⟨r,?_⟩
  by_contra bad
  have o := h.wall_cokernel s c.src w r
  have a : Nontrivial ((P.sub (ker p)).quot (range r)).V := by
    apply not_subsingleton_iff_nontrivial.mp
    intro sub
    apply bad
    intro x
    exact (show x ∈ range r from (Submodule.Quotient.mk_eq_zero (range r)).mp
      (@Subsingleton.elim ((P.sub (ker p)).quot (range r)).V sub _ _))
  obtain ⟨t,st,_,_⟩ := h.wall_epi s o a
  let g := t.comp (range r).mkQ
  have : Nontrivial S.V := (s.brick h.d h.c).1
  have nq : q ≠ 0 := fun z ↦ by
    obtain ⟨y,ny⟩ := exists_ne (0 : S.V)
    obtain ⟨x,ex⟩ := sur y
    exact ny (ex.symm.trans (DFunLike.congr_fun z _))
  obtain ⟨u,hu⟩ := cyclic h s c no nq g
  have uz : u = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := c.onto y
    have e : q (r x) = p x := DFunLike.congr_fun hr x
    have z : (range r).mkQ (r x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self _ _)
    exact (congrArg u e.symm).trans ((DFunLike.congr_fun hu (r x)).symm.trans
      ((congrArg t z).trans (map_zero t)))
  obtain ⟨y,ny⟩ := exists_ne (0 : S.V)
  obtain ⟨x,ex⟩ := st.comp (range r).mkQ_surjective y
  exact ny (ex.symm.trans ((DFunLike.congr_fun hu x).trans (DFunLike.congr_fun uz _)))

theorem unit (u : Module.End A P.V) (n : p.comp u ≠ 0) : IsUnit u := by
  have sur := c.essential c.src u (s.epi h.d h.c c.src.1 _ n)
  exact (Module.End.isUnit_iff u).mpr
    ⟨(LinearMap.injective_iff_surjective (f := u.restrictScalars k)).mpr sur,sur⟩

theorem principal [Infinite k] (no : Discrete k A) :
    ∃ v : Module.End A P.V, IsNilpotent v ∧
      (∀ x, ¬ IsUnit x → ∃ y, x = v*y) ∧ (∀ x, ¬ IsUnit x → ∃ y, x = y*v) := by
  obtain ⟨r,sur⟩ := onto_radical h s c no
  let v : Module.End A P.V := (ker p).subtype.comp r
  have gen : ∀ x, ¬ IsUnit x → ∃ y, x = v*y := by
    intro t n
    have z := Classical.byContradiction fun nz ↦ n (unit h s c t nz)
    let f := t.codRestrict (ker p) (fun x ↦ mem_ker.mpr (DFunLike.congr_fun z x))
    obtain ⟨u,hu⟩ := c.proj c.src (h.wall_kernel s c.src c.tgt p) r sur f
    exact ⟨u,LinearMap.ext fun x ↦ congrArg Subtype.val (DFunLike.congr_fun hu.symm x)⟩
  have : Nontrivial S.V := (s.brick h.d h.c).1
  obtain ⟨a,na⟩ := exists_ne (0 : S.V)
  obtain ⟨b,eb⟩ := c.onto a
  have nv : ¬ IsUnit v := fun u ↦ by
    obtain ⟨t,ht⟩ := ((Module.End.isUnit_iff _).mp u).2 b
    exact na (eb.symm.trans ((congrArg p ht.symm).trans (mem_ker.mp (r t).property)))
  have nl : IsNilpotent v := by
    apply Chain.nil k
    intro t
    apply unit h s c
    intro z
    have e : p (b - (r (t b)).val) = 0 := DFunLike.congr_fun z b
    rw [map_sub,mem_ker.mp (r (t b)).property,sub_zero,eb] at e
    exact na e
  have rad : ∀ t, ¬ IsUnit (t*v) := by
    intro t m
    have i : Injective v := Injective.of_comp (f := t) ((Module.End.isUnit_iff _).mp m).1
    exact nv ((Module.End.isUnit_iff _).mpr ⟨i,
      (LinearMap.injective_iff_surjective (f := v.restrictScalars k)).mp i⟩)
  exact ⟨v,nl,gen,Chain.both k nl rad gen⟩

theorem comparable [Infinite k] (no : Discrete k A) (x y : Module.End A P.V) :
    (∃ t : Module.End A P.V, x = t.comp y) ∨ (∃ t : Module.End A P.V, y = t.comp x) :=
  let ⟨_,n,_,g⟩ := principal h s c no
  Chain.compare n g x y

theorem comparable_range [Infinite k] (no : Discrete k A) (x y : Module.End A P.V) :
    range x ≤ range y ∨ range y ≤ range x := by
  obtain ⟨r,n,g,_⟩ := principal h s c no
  by_cases a : x = 0
  · exact Or.inl (by rw [a,range_zero]; exact bot_le)
  by_cases b : y = 0
  · exact Or.inr (by rw [b,range_zero]; exact bot_le)
  obtain ⟨i,u,rfl⟩ := Chain.order_right n g a
  obtain ⟨j,v,rfl⟩ := Chain.order_right n g b
  have l (d m : ℕ) (w t : (Module.End A P.V)ˣ) :
      range (r^(d+m)*w.val) ≤ range (r^d*t.val) := by
    rw [pow_add,mul_assoc]
    rintro _ ⟨a,rfl⟩
    obtain ⟨z,hz⟩ := ((Module.End.isUnit_iff _).mp t.isUnit).2 ((r^m*w.val) a)
    exact ⟨z,congrArg (r^d) hz⟩
  rcases le_total i j with e | e
  · obtain ⟨m,rfl⟩ := exists_add_of_le e
    exact Or.inr (l _ m _ _)
  · obtain ⟨m,rfl⟩ := exists_add_of_le e
    exact Or.inl (l _ m _ _)

end Cover
end LiftingProblem.BT3.FinitePart
