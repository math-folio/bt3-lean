module
public import LiftingProblem.BT3ExtensionStep

/-! # A4. The image of an extension, before quotienting by coboundaries -/
@[expose] public section
noncomputable section
namespace LiftingProblem.BT3.FinitePart
open Module LinearMap Function
universe u
variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
variable {C W : Set (Obj k A)} {X Y Z T U V : Obj k A}
namespace Extension

abbrev Cycle (T X : Obj k A) := cycles k A T.V X.V

def Realizes (i : X.V →ₗ[A] Z.V) (f : T.V →ₗ[k] Z.V) (c : Cycle T X) : Prop :=
  ∀ a x, i (c.val a x) = a • f x - f (a • x)

def space (i : X.V →ₗ[A] Z.V) (T : Obj k A) : Submodule k (Cycle T X) where
  carrier := {c | ∃ f, Realizes i f c}
  zero_mem' := ⟨0,fun _ _ ↦ by
    change i 0 = _ • (0 : Z.V) - 0
    rw [map_zero,smul_zero,sub_zero]⟩
  add_mem' := by
    rintro c d ⟨f,a⟩ ⟨g,b⟩
    exact ⟨f+g,fun r x ↦ by
      change i (c.val r x + d.val r x) = r • (f x + g x) - (f (r • x) + g (r • x))
      rw [map_add,a,b,smul_add]
      abel⟩
  smul_mem' := by
    rintro t c ⟨f,a⟩
    exact ⟨t • f,fun r x ↦ by
      change i (t • c.val r x) = r • t • f x - t • f (r • x)
      rw [LinearMap.map_smul_of_tower,a,smul_sub,smul_comm r t]⟩

def coboundaries (T X : Obj k A) : Submodule k (Cycle T X) :=
  space (X := X) (Z := X) LinearMap.id T

structure Family (W : Set (Obj k A)) (X : Obj k A) where
  spaces : ∀ T : Obj k A, Submodule k (Cycle T X)
  lower : ∀ T ∈ W, coboundaries T X ≤ spaces T
  pull : ∀ {U T : Obj k A}, U ∈ W → T ∈ W → ∀ p : U.V →ₗ[A] T.V,
    ∀ c ∈ spaces T, Obj.pull T U X p c ∈ spaces U

def image (W : Set (Obj k A)) (i : X.V →ₗ[A] Z.V) : Family W X where
  spaces := space i
  lower := by
    rintro T _ c ⟨f,h⟩
    exact ⟨(i.restrictScalars k).comp f,fun a x ↦ by
      change i (c.val a x) = a • i (f x) - i (f (a • x))
      rw [show c.val a x = _ from h a x,map_sub,map_smul]⟩
  pull := by
    rintro U T _ _ p c ⟨f,h⟩
    exact ⟨f.comp (p.restrictScalars k),fun a x ↦ by
      change i (c.val a (p x)) = a • f (p x) - f (p (a • x))
      rw [map_smul,h]⟩

def Preserves (F : Family W X) (G : Family W Y) (u : X.V →ₗ[A] Y.V) : Prop :=
  ∀ T ∈ W, ∀ c ∈ F.spaces T, Obj.push T X Y u c ∈ G.spaces T

variable {i : X.V →ₗ[A] Z.V} {j : Y.V →ₗ[A] V.V} {u : X.V →ₗ[A] Y.V}

theorem preserves_of_map (g : Z.V →ₗ[A] V.V) (e : g.comp i = j.comp u) :
    Preserves (image W i) (image W j) u := by
  rintro T _ c ⟨f,h⟩
  exact ⟨(g.restrictScalars k).comp f,fun a x ↦ by
    change j (u (c.val a x)) = a • g (f x) - g (f (a • x))
    rw [← show g (i (c.val a x)) = j (u (c.val a x)) from DFunLike.congr_fun e _,h,map_sub,map_smul]⟩

theorem cycle_of_section (hi : Injective i) (f : T.V →ₗ[k] Z.V)
    (e : ∀ (a : A) x, a • f x - f (a • x) ∈ range i) :
    ∃ c : Cycle T X, Realizes i f c := by
  obtain ⟨r,hr⟩ := exists_leftInverse_of_injective (i.restrictScalars k) (ker_eq_bot.mpr hi)
  let l := fun (a : A) (x : T.V) ↦ r (a • f x - f (a • x))
  have el (a x) : i (l a x) = a • f x - f (a • x) := by
    obtain ⟨y,hy⟩ := e a x
    unfold l
    rw [← hy,show r (i y) = y from DFunLike.congr_fun hr y]
  let b := LinearMap.mk₂ k l
    (fun a b x ↦ hi (by rw [map_add,el,el,el,add_smul,add_smul,map_add]; abel))
    (fun t a x ↦ hi (by rw [LinearMap.map_smul_of_tower,el,el,smul_assoc,smul_assoc,
      map_smul,smul_sub]))
    (fun a x y ↦ hi (by rw [map_add,el,el,el,smul_add,map_add,map_add,smul_add]; abel))
    (fun t a x ↦ hi (by rw [LinearMap.map_smul_of_tower,el,el,smul_comm a t,
      map_smul,map_smul,smul_comm a t,smul_sub]))
  refine ⟨⟨b,fun a b x ↦ hi ?_⟩,el⟩
  change i (l (a*b) x) = i (a • l b x + l a (b • x))
  rw [map_add,map_smul,el,el,el,mul_smul,mul_smul,smul_sub]
  abel

theorem lift (hi : Injective i) (w : Z.quot (range i) ∈ W)
    (m : Preserves (image W i) (image W j) u) :
    ∃ g : Z.V →ₗ[A] V.V, g.comp i = j.comp u := by
  let q : Z.V →ₗ[A] (Z.quot (range i)).V := (range i).mkQ
  obtain ⟨f,hf⟩ := exists_rightInverse_of_surjective (q.restrictScalars k)
    (range_eq_top.mpr (range i).mkQ_surjective)
  have rf (x) : q (f x) = x := DFunLike.congr_fun hf x
  have zi (x) : q (i x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self i x)
  obtain ⟨c,hc⟩ := cycle_of_section (T := Z.quot (range i)) hi f (fun a x ↦ by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change q _ = 0
    rw [map_sub,map_smul,rf,rf,sub_self])
  obtain ⟨t,ht⟩ := m _ w c ⟨f,hc⟩
  obtain ⟨r,hr⟩ := exists_leftInverse_of_injective (i.restrictScalars k) (ker_eq_bot.mpr hi)
  have ri (x) : r (i x) = x := DFunLike.congr_fun hr x
  let g := (j.comp u).restrictScalars k ∘ₗ (r.comp
    (LinearMap.id - f.comp (q.restrictScalars k))) + t.comp (q.restrictScalars k)
  have gi (x) : g (i x) = j (u x) := by
    change j (u (r (i x - f (q (i x))))) + t (q (i x)) = _
    rw [zi,map_zero,map_zero,sub_zero,ri,add_zero]
  have gf (x) : g (f x) = t x := by
    change j (u (r (f x - f (q (f x))))) + t (q (f x)) = _
    rw [rf,sub_self,map_zero,map_zero,map_zero,zero_add]
  have sm (a : A) (z) : g (a • z) = a • g z := by
    obtain ⟨y,hy⟩ := (show z - f (q z) ∈ range i from (Submodule.Quotient.mk_eq_zero _).mp
      (show q (z - f (q z)) = 0 by rw [map_sub,rf,sub_self]))
    have ev (x) : g (a • f x) = a • g (f x) := by
      have l : j (u (c.val a x)) = a • t x - t (a • x) := ht a x
      have v := congrArg g (hc a x)
      rw [gi,l,map_sub,gf] at v
      rw [gf]
      exact (sub_left_inj.mp v).symm
    calc
      g (a • z) = g (a • (i y + f (q z))) := by rw [hy,sub_add_cancel]
      _ = a • g (i y + f (q z)) := by
        rw [smul_add,map_add,← map_smul,gi,ev,map_smul,map_smul,map_add,gi,smul_add]
      _ = _ := by rw [hy,sub_add_cancel]
  exact ⟨{ g.toAddMonoidHom with map_smul' := sm },LinearMap.ext gi⟩

end Extension
end LiftingProblem.BT3.FinitePart
