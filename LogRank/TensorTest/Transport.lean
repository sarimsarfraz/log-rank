module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Isometric transport from a Gram matrix

The input family must span the source. The target family may have any
codimension. The joint span of the paired feature vectors is the graph
of a unique linear isometry.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace LogRank.TensorTest

variable {S T V W Z : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
  {x : S → V} {y : S → W} {z : S → Z}

def Spans (x : S → V) : Prop := Submodule.span ℂ (Set.range x) = ⊤

def GramEq (x : S → V) (y : S → W) : Prop :=
  ∀ s t, inner ℂ (x s) (x t) = inner ℂ (y s) (y t)

lemma Spans.induction (hx : Spans x) {p : V → Prop} (hs : ∀ s, p (x s)) (hz : p 0)
    (ha : ∀ u v, p u → p v → p (u + v)) (hm : ∀ c : ℂ, ∀ v, p v → p (c • v)) (v : V) : p v := by
  have hv := Submodule.eq_top_iff'.mp hx v
  induction hv using Submodule.span_induction with
  | mem _ h => obtain ⟨s, rfl⟩ := h; exact hs s
  | zero => exact hz
  | add _ _ _ _ h₁ h₂ => exact ha _ _ h₁ h₂
  | smul _ _ _ h => exact hm _ _ h

lemma Spans.of_comp (π : T → S) (h : Spans (x ∘ π)) : Spans x := by
  exact top_unique (h.ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ _)))

lemma Spans.comp (hx : Spans x) (π : T → S) (hπ : ∀ s, ∃ t, x (π t) = x s) :
    Spans (x ∘ π) := by
  apply top_unique
  refine hx.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨s, rfl⟩
  exact hπ s

lemma GramEq.refl (x : S → V) : GramEq x x := fun _ _ => rfl
lemma GramEq.symm (h : GramEq x y) : GramEq y x := fun s t => (h s t).symm
lemma GramEq.trans (h : GramEq x y) (h' : GramEq y z) : GramEq x z :=
  fun s t => (h s t).trans (h' s t)

lemma GramEq.comp (h : GramEq x y) (π : T → S) : GramEq (x ∘ π) (y ∘ π) :=
  fun s t => h (π s) (π t)

private def graph (x : S → V) (y : S → W) : Submodule ℂ (V × W) :=
  Submodule.span ℂ (Set.range (fun s => (x s, y s)))

private lemma graph_mem (x : S → V) (y : S → W) (s : S) : (x s, y s) ∈ graph x y :=
  Submodule.subset_span ⟨s, rfl⟩

private lemma graph_inner (h : GramEq x y) {v w : V × W}
    (hv : v ∈ graph x y) (hw : w ∈ graph x y) :
    inner ℂ v.1 w.1 = inner ℂ v.2 w.2 := by
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨s, rfl⟩ := hv
    induction hw using Submodule.span_induction with
    | mem _ hw => obtain ⟨t, rfl⟩ := hw; exact h s t
    | zero => simp
    | add _ _ _ _ h₁ h₂ => simp only [Prod.fst_add, Prod.snd_add, inner_add_right, h₁, h₂]
    | smul _ _ _ h₁ => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, h₁]
  | zero => simp
  | add _ _ _ _ h₁ h₂ => simp only [Prod.fst_add, Prod.snd_add, inner_add_left, h₁, h₂]
  | smul _ _ _ h₁ => simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, h₁]

private lemma graph_unique (h : GramEq x y) {u : V} {v w : W}
    (hv : (u, v) ∈ graph x y) (hw : (u, w) ∈ graph x y) : v = w := by
  have hd := (graph x y).sub_mem hv hw
  have hi := graph_inner h hd hd
  change inner ℂ (u - u) (u - u) = inner ℂ (v - w) (v - w) at hi
  rw [sub_self, inner_zero_right] at hi
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hi.symm)

private lemma graph_total (hx : Spans x) (y : S → W) (v : V) :
    ∃ w, (v, w) ∈ graph x y := by
  refine hx.induction (p := fun v => ∃ w, (v, w) ∈ graph x y)
    (fun s => ⟨y s, graph_mem x y s⟩) ⟨0, (graph x y).zero_mem⟩ ?_ ?_ v
  · rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, (graph x y).add_mem ha hb⟩
  rintro c _ ⟨a, ha⟩
  exact ⟨c • a, (graph x y).smul_mem c ha⟩

theorem exists_transport (hx : Spans x) (h : GramEq x y) :
    ∃ L : V →ₗᵢ[ℂ] W, ∀ s, L (x s) = y s := by
  choose f hf using graph_total hx y
  let L : V →ₗ[ℂ] W := {
    toFun := f
    map_add' := fun a b => graph_unique h (hf _) ((graph x y).add_mem (hf a) (hf b))
    map_smul' := fun c a => graph_unique h (hf _) ((graph x y).smul_mem c (hf a)) }
  exact ⟨L.isometryOfInner (fun a b => (graph_inner h (hf a) (hf b)).symm),
    fun s => graph_unique h (hf _) (graph_mem x y s)⟩

/-- The unique linear isometry taking the spanning source features to
their prescribed targets. -/
def transport (hx : Spans x) (h : GramEq x y) : V →ₗᵢ[ℂ] W :=
  (exists_transport hx h).choose

@[simp] lemma transport_apply (hx : Spans x) (h : GramEq x y) (s : S) :
    transport hx h (x s) = y s :=
  (exists_transport hx h).choose_spec s

lemma Spans.ext (hx : Spans x) {F G : V →ₗᵢ[ℂ] W} (h : ∀ s, F (x s) = G (x s)) : F = G := by
  apply LinearIsometry.ext
  exact hx.induction (p := fun v => F v = G v) h (by simp)
    (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun _ _ ha => by rw [map_smul, map_smul, ha])

lemma transport_unique (hx : Spans x) (h : GramEq x y) {F : V →ₗᵢ[ℂ] W}
    (hf : ∀ s, F (x s) = y s) : F = transport hx h :=
  hx.ext fun s => (hf s).trans (transport_apply hx h s).symm

lemma transport_restrict (π : T → S) (hx : Spans x) (h : GramEq x y)
    (hπ : Spans (x ∘ π)) : transport hπ (h.comp π) = transport hx h := by
  symm
  exact transport_unique hπ _ fun t => transport_apply hx h (π t)

lemma transport_comp (hx : Spans x) (hy : Spans y) (h : GramEq x y) (h' : GramEq y z) :
    (transport hy h').comp (transport hx h) = transport hx (h.trans h') := by
  apply transport_unique
  intro s
  simp

lemma transport_comp_apply (hx : Spans x) (hy : Spans y)
    (h : GramEq x y) (h' : GramEq y z) (v : V) :
    transport hy h' (transport hx h v) = transport hx (h.trans h') v :=
  DFunLike.congr_fun (transport_comp hx hy h h') v

end LogRank.TensorTest
