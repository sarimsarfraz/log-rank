module

public import LogRank.OrderedAlgebraic.Line

/-!
# A pair of full witnesses uniquely aligns the window
-/

@[expose] public section
noncomputable section
namespace LogRank.OrderedAlgebraic
open LogRank.Ordered Finset
open scoped Classical

variable {X Y V : Type} [AddCommGroup V] [Module ℝ V] {t m k l r : ℕ}
  {s : ℕ → X → Y → V}

variable {x x' : X} {y : Y} {i j : ℕ} {S : Finset X} {T : Finset Y}

def samples (s : ℕ → X → Y → V) (t l r : ℕ) (x : X) (y : Y) (i : ↥(Icc l r)) :=
  lift t (s i x y)

def window (s : ℕ → X → Y → V) (t l r : ℕ) (x : X) (y : Y) :=
  Submodule.span ℝ (Set.range (samples s t l r x y))

lemma in_window (s : ℕ → X → Y → V) (t : ℕ) (x : X) (y : Y) (hi : i ∈ Icc l r) :
    lift t (s i x y) ∈ window s t l r x y :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

lemma window_le (hr : r ≤ m) : window s t l r x y ≤ pathSpan s t m x y := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact lift_mem s t x y ((mem_Icc.mp a.property).2.trans hr)

/-- A maximal witness spans every lifted sample in the window. -/
lemma full {τ : Times l r k} (hq : ¬ Event (w t) s (k+1) l r x y)
    (hw : w t k (record s i τ x y)) :
    window s t l r x y ≤ Submodule.span ℝ (Set.range (samples s t l r x y ∘ τ)) := by
  have hi : LinearIndependent ℝ (samples s t l r x y ∘ τ) :=
    (shift k (fun a => s (τ a) x y) (s i x y)).mp hw
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  by_contra he
  refine hq ⟨Fin.cons a τ,?_⟩
  change LinearIndependent ℝ (samples s t l r x y ∘ Fin.cons a τ)
  rw [Fin.comp_cons]
  exact hi.finCons he

/-- Reconstruct the translation carrying the first window to a second input
in a common column. Only the marker data are shared. -/
theorem transport (hq : Quiet (w t) s (k+1) l r S T)
    (hi : Marker (w t) s k l r i S T)
    (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T)
    (z : V) (hz : lift t z ∈ window s t l r x y) :
    lift t (z + (s i x' y - s i x y)) ∈ window s t l r x' y := by
  obtain ⟨_,τ,⟨f,hf⟩,hw⟩ := hi
  let A := translate t (s i x' y - s i x y)
  have hle : window s t l r x y ≤ (window s t l r x' y).comap A := by
    refine (full (hq x hx y hy) (hw x hx y hy)).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨a,rfl⟩
    have he : s (τ a) x y - s i x y = s (τ a) x' y - s i x' y :=
      congrFun ((hf x hx y hy).trans (hf x' hx' y hy).symm) a
    have hs : s (τ a) x y + (s i x' y - s i x y) = s (τ a) x' y := by
      rw [add_sub_left_comm,he,add_sub_cancel]
    apply Submodule.mem_comap.mpr
    change translate t _ (lift t (s (τ a) x y)) ∈ _
    rw [translate_lift,hs]
    exact in_window s t x' y (τ a).property
  simpa only [A,translate_lift] using (Submodule.mem_comap.mp (hle hz))

/-- Two markers in the same vertical slice differ by the same displacement
for every row. Otherwise the forward transport at i followed by the reverse
transport at j would give a nonzero translation preserving the lifted span. -/
theorem align_pair (hf : LineFree s t m) (hr : r ≤ m)
    (hq : Quiet (w t) s (k+1) l r S T)
    (hi : Marker (w t) s k l r i S T)
    (hj : Marker (w t) s k l r j S T)
    (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) :
    delta s i j x y = delta s i j x' y := by
  apply sub_eq_zero.mp
  have he : delta s i j x y - delta s i j x' y =
      (s i x' y - s i x y) + (s j x y - s j x' y) := by unfold delta; abel
  rw [he]
  refine no_shift (window_le hr) hf (in_window s t x y hi.1) ?_
  intro z hz
  rw [← add_assoc]
  exact transport hq hj hx' hx hy _ (transport hq hi hx hx' hy z hz)

theorem alignment (hf : LineFree s t m) (d : ℕ) : Alignment (w t) s m d := by
  intro k _ _ l r _ hr S T hq i j hi hj
  rcases S.eq_empty_or_nonempty with hem|⟨x',hx'⟩
  · exact ⟨0,by simp [hem]⟩
  exact ⟨delta s i j x',fun _ hx _ hy => align_pair hf hr hq hi hj hx hx' hy⟩

theorem rules (ht : 0 < t) (hf : LineFree s t m) {d : ℕ}
    (hd : Detects (w t) s m d) : Rules (w t) s m d :=
  ⟨pair ht,distinct,shift,alignment hf d,hd⟩

#print axioms alignment
#print axioms rules

end LogRank.OrderedAlgebraic
