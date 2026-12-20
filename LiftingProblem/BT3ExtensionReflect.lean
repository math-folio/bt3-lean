module
public import LiftingProblem.BT3ExtensionImage

/-! # A4. Detecting indecomposables and their isomorphisms -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

def Atomic (F : Family W X) : Prop :=
  Nontrivial X.V ∧ ∀ u : Module.End A X.V, Preserves F F u → u.comp u = u →
    u = 0 ∨ u = LinearMap.id

def Equivalent (F : Family W X) (G : Family W Y) : Prop :=
  ∃ e : X.V ≃ₗ[A] Y.V, Preserves F G e.toLinearMap ∧ Preserves G F e.symm.toLinearMap

variable {i : X.V →ₗ[A] Z.V} {j : Y.V →ₗ[A] V.V}

theorem fitting (a : Indecomposable A Z.V) (g : Module.End A Z.V) :
    Bijective g ∨ IsNilpotent g := by
  have : IsArtinian A Z.V := isArtinian_of_tower k (by infer_instance)
  have : IsNoetherian A Z.V := isNoetherian_of_tower k (by infer_instance)
  obtain ⟨n,h⟩ := (Filter.eventually_atTop.1 g.eventually_isCompl_ker_pow_range_pow)
  rcases a.2 _ _ (h (n+1) (Nat.le_succ n)) with l | r
  · have inn := ker_eq_bot.mp l
    rw [pow_succ] at inn
    have inj : Injective g := Injective.of_comp (f := (g^n : Module.End A Z.V)) inn
    exact Or.inl ⟨inj,(LinearMap.injective_iff_surjective (f := g.restrictScalars k)).mp inj⟩
  · exact Or.inr ⟨_,range_eq_bot.mp r⟩

theorem injective_of_fixes (a : Indecomposable A Z.V) (hi : Injective i) (n : Nontrivial X.V)
    (g : Module.End A Z.V) (e : g.comp i = i) : Bijective g := by
  apply (fitting a g).resolve_right
  rintro ⟨m,z⟩
  have pow (l : ℕ) : (g^l).comp i = i := by
    induction l with
    | zero => rw [pow_zero]; rfl
    | succ l ih =>
      rw [pow_succ']
      exact LinearMap.ext fun x ↦ (congrArg g (DFunLike.congr_fun ih x)).trans
        (DFunLike.congr_fun e x)
  obtain ⟨x,nx⟩ := exists_ne (0 : X.V)
  have o := pow m
  rw [z] at o
  exact nx (hi ((DFunLike.congr_fun o.symm x).trans (map_zero i).symm))

theorem atomic_image (a : Indecomposable A Z.V) (hi : Injective i)
    (n : Nontrivial X.V) (m : Z.quot (range i) ∈ W) : Atomic (image W i) := by
  refine ⟨n,fun u h t ↦ ?_⟩
  obtain ⟨g,e⟩ := lift hi m h
  have fix (x) : g (i (u x)) = i (u x) := (DFunLike.congr_fun e (u x)).trans
    (congrArg i (DFunLike.congr_fun t x))
  rcases fitting a g with b | ⟨l,z⟩
  · exact Or.inr (LinearMap.ext fun x ↦ hi (b.1
      ((fix x).trans (DFunLike.congr_fun e x).symm)))
  · have pow (r : ℕ) (x) : (g^r) (i (u x)) = i (u x) := by
      induction r with
      | zero => rw [pow_zero]; rfl
      | succ r ih => rw [pow_succ',mul_apply_eq_comp,ih,fix]
    exact Or.inl (LinearMap.ext fun x ↦ hi (((pow l x).symm.trans
      (DFunLike.congr_fun z _)).trans (map_zero i).symm))

theorem reflect_iso (a : Indecomposable A Z.V) (b : Indecomposable A V.V)
    (hi : Injective i) (hj : Injective j) (n : Nontrivial X.V)
    (m : Z.quot (range i) ∈ W) (l : V.quot (range j) ∈ W)
    (eq : Equivalent (image W i) (image W j)) : Nonempty (Z.V ≃ₗ[A] V.V) := by
  obtain ⟨e,h,r⟩ := eq
  obtain ⟨f,hf⟩ := lift hi m h
  obtain ⟨g,hg⟩ := lift hj l r
  have gf := injective_of_fixes a hi n (g.comp f) (by
    rw [LinearMap.comp_assoc,hf,← LinearMap.comp_assoc,hg]
    exact LinearMap.ext fun x ↦ congrArg i (e.symm_apply_apply x))
  have n' := e.symm.toEquiv.nontrivial
  have fg := injective_of_fixes b hj n' (f.comp g) (by
    rw [LinearMap.comp_assoc,hg,← LinearMap.comp_assoc,hf]
    exact LinearMap.ext fun x ↦ congrArg j (e.apply_symm_apply x))
  exact ⟨LinearEquiv.ofBijective f ⟨Injective.of_comp (f := g) gf.1,
    fun y ↦ by obtain ⟨x,hx⟩ := fg.2 y; exact ⟨g x,hx⟩⟩⟩

end Extension
end LiftingProblem.BT3.FinitePart
