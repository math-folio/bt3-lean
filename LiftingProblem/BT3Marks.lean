module

public import LiftingProblem.BT3Count

/-! # From one scalar-rigid configuration to the full label set (BT3 §9.1) -/

@[expose] public section

noncomputable section

namespace LiftingProblem.BT3

open LinearMap Cardinal

universe u v
variable {k L ι : Type u} {δ : Type v} [Field k] [AddCommGroup L] [Module k L]

/-- Morphisms are required to respect each marked subspace individually. -/
def Respects (P Q : δ → Submodule k L) (f : Module.End k L) : Prop :=
  ∀ i x, x ∈ P i → f x ∈ Q i

/-- The single configuration required as input. -/
def ScalarRigid (P : δ → Submodule k L) : Prop :=
  ∀ u, Respects P P u → ∃ c : k, ∀ x, u x = c • x

def diagonal (b : Module.Basis ι k L) (f : ι → k) : Module.End k L :=
  b.constr k fun i ↦ f i • b i

theorem diagonal_apply (b : Module.Basis ι k L) (f : ι → k) (i : ι) :
    diagonal b f (b i) = f i • b i := b.constr_basis k _ i

/-- The two axes, diagonal, label graph and all original marks in the first axis. -/
def doubled (b : Module.Basis ι k L) (P : δ → Submodule k L) (f : ι → k) :
    Fin 4 ⊕ δ → Submodule k (L × L)
  | .inl 0 => (⊤ : Submodule k L).prod ⊥
  | .inl 1 => (⊥ : Submodule k L).prod ⊤
  | .inl 2 => (LinearMap.id : Module.End k L).graph
  | .inl 3 => (diagonal b f).graph
  | .inr i => (P i).prod ⊥

variable {b : Module.Basis ι k L} {P : δ → Submodule k L} {f g : ι → k}
    {F : Module.End k (L × L)}

theorem Respects.scalar (hr : ScalarRigid P)
    (h : Respects (doubled b P f) (doubled b P g) F) :
    ∃ c : k, ∀ x, F x = c • x :=
  let u := (fst k L L).comp (F.comp (inl k L L))
  let v := (snd k L L).comp (F.comp (inr k L L))
  have h₁ : ∀ x, F (x, 0) = (u x, 0) := fun x ↦ Prod.ext rfl
    ((Submodule.mem_bot _).mp (Submodule.mem_prod.mp (h (.inl 0) (x, 0)
      (Submodule.mem_prod.mpr ⟨Submodule.mem_top, Submodule.zero_mem _⟩))).2)
  have h₂ : ∀ y, F (0, y) = (0, v y) := fun y ↦ Prod.ext
    ((Submodule.mem_bot _).mp (Submodule.mem_prod.mp (h (.inl 1) (0, y)
      (Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, Submodule.mem_top⟩))).1) rfl
  have hxy : ∀ x y, F (x, y) = (u x, v y) := fun x y ↦
    calc
      _ = F ((x, 0) + (0, y)) := congrArg F (Prod.ext (add_zero x).symm (zero_add y).symm)
      _ = F (x, 0) + F (0, y) := map_add F _ _
      _ = (u x, 0) + (0, v y) := congrArg₂ (· + ·) (h₁ x) (h₂ y)
      _ = (u x, v y) := Prod.ext (add_zero _) (zero_add _)
  have hd : ∀ x, v x = u x := fun x ↦
    (LinearMap.mem_graph_iff (LinearMap.id : Module.End k L) (u x, v x)).mp
      ((hxy x x) ▸ h (.inl 2) (x, x) ((LinearMap.mem_graph_iff LinearMap.id _).mpr rfl))
  have hu : Respects P P u := fun i x hx ↦
    (Submodule.mem_prod.mp (h (.inr i) (x, 0)
      (Submodule.mem_prod.mpr ⟨hx, Submodule.zero_mem _⟩))).1
  match hr u hu with
  | ⟨c, hc⟩ => ⟨c, fun (x, y) ↦ (hxy x y).trans (Prod.ext (hc x) ((hd y).trans (hc y)))⟩

theorem Respects.same_label (h : Respects (doubled b P f) (doubled b P g) F)
    {c : k} (hc : ∀ x, F x = c • x) (hn : c ≠ 0) : f = g :=
  have hd : ∀ x, c • diagonal b f x = diagonal b g (c • x) := fun x ↦
    (LinearMap.mem_graph_iff (diagonal b g) (c • (x, diagonal b f x))).mp
      ((hc (x, diagonal b f x)) ▸ h (.inl 3) (x, diagonal b f x)
        ((LinearMap.mem_graph_iff (diagonal b f) _).mpr rfl))
  funext fun i ↦ smul_left_injective k (b.ne_zero i)
    ((diagonal_apply b f i).symm.trans ((smul_right_injective _ hn
      ((hd (b i)).trans (map_smul (diagonal b g) c (b i)))).trans (diagonal_apply b g i)))

theorem doubled_iff (hr : ScalarRigid P) :
    Respects (doubled b P f) (doubled b P g) F ↔
      (∃ c : k, ∀ x, F x = c • x) ∧ (f ≠ g → F = 0) :=
  ⟨fun h ↦
    match h.scalar hr with
    | ⟨c, hc⟩ => ⟨⟨c, hc⟩, fun hn ↦
      have hz : c = 0 := Classical.byContradiction fun hne ↦ hn (h.same_label hc hne)
      LinearMap.ext fun x ↦ (hc x).trans (hz.symm ▸ zero_smul k x)⟩,
   fun ⟨⟨c, hc⟩, h⟩ i x hx ↦
    letI := Classical.propDecidable
    if he : f = g then (hc x).symm ▸ (doubled b P g i).smul_mem c (he ▸ hx)
    else (h he).symm ▸ (doubled b P g i).zero_mem⟩

theorem doubled_proper [Nonempty ι] (i : Fin 4 ⊕ δ) : doubled b P f i ≠ ⊤ :=
  let q := Classical.arbitrary ι
  let w := b q
  have hw : w ≠ 0 := b.ne_zero q
  have hp : ∀ D : Module.End k L, D.graph ≠ ⊤ := fun D h ↦ hw
    (((D.mem_graph_iff (0, w)).mp (h.symm ▸ Submodule.mem_top)).trans (D.map_zero))
  have ha : ∀ U : Submodule k L, U.prod (⊥ : Submodule k L) ≠ ⊤ := fun U h ↦
    have hm : (0, w) ∈ U.prod (⊥ : Submodule k L) := h.symm ▸ Submodule.mem_top
    hw ((Submodule.mem_bot _).mp (Submodule.mem_prod.mp hm).2)
  match i with
  | .inl 0 => ha ⊤
  | .inl 1 => fun h ↦
    have hm : (w, 0) ∈ doubled b P f (.inl 1) := h.symm ▸ Submodule.mem_top
    hw ((Submodule.mem_bot _).mp (Submodule.mem_prod.mp hm).1)
  | .inl 2 => hp LinearMap.id
  | .inl 3 => hp (diagonal b f)
  | .inr j => ha (P j)

/-- An infinite rank is unchanged by doubling. -/
theorem doubled_rank [Infinite ι] (b : Module.Basis ι k L) :
    Module.rank k (L × L) = #ι :=
  have hl : lift.{u} (Module.rank k L) = #ι := (lift_id _).trans b.mk_eq_rank''.symm
  rank_prod.trans ((congrArg₂ (· + ·) hl hl).trans (add_eq_self (aleph0_le_mk ι)))

theorem doubled_injective [Nonempty ι] (hr : ScalarRigid P) (b : Module.Basis ι k L) :
    Function.Injective (doubled b P) :=
  fun {i j} h ↦
    have hs : Respects (doubled b P i) (doubled b P j) LinearMap.id :=
      fun a _ hx ↦ (congrFun h a) ▸ hx
    Classical.byContradiction fun hn ↦
      let m := Classical.arbitrary ι
      b.ne_zero m (congrArg Prod.fst (LinearMap.congr_fun
        ((doubled_iff hr).mp hs |>.2 hn) (b m, 0)))

theorem doubled_card [Nonempty ι] (hr : ScalarRigid P) (b : Module.Basis ι k L) :
    #(Set.range (doubled b P)) = lift.{v} (#k ^ #ι) :=
  (lift_id'.{u,v} _).symm.trans ((mk_range_eq_of_injective (doubled_injective hr b)).trans
    ((congrFun lift_umax.{u,v} _).trans (congrArg lift.{v} (power_def k ι).symm)))

end LiftingProblem.BT3
