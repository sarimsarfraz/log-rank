module

public import LogRank.GroupClosure.Piece
public import LogRank.GroupTests.Events

/-! A finite family of stored character equations can be realized on
one common subgroup. Along the sequence of counterexamples we keep
the same finite test event for each visible input and enlarge the list
of constraints only by retaining a positive fraction of its tests. -/

@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.GroupTests

open GroupClosure GroupFusion Parent

abbrev Source (X : Model) := ∀ i, Data (X.P i) (X.p i)

variable {X : Model} {I : Type}

def Cheap (D : Source X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, (D i).cost ≤ ε

abbrev values (w : Finset I → Label X I) (i : ℕ) (x : Input X I i) : Finset I → X.A i :=
  fun v => w v i x

variable [DecidableEq I]

def Placed (E : Event X I) (H : Region X) (w : Finset I → Label X I)
    (S : Finset (Finset I)) (g : Label X I) : Prop :=
  ∀ᶠ i in U, ∀ x, E i x → Realized (X.P i) (H i) (values w i x) S (g i x)

variable {E F : Event X I} {H : Region X} {w : Finset I → Label X I}
  {S : Finset (Finset I)} {g : Label X I}

lemma Placed.shrink (h : Placed E H w S g) (hf : Refines F E) : Placed F H w S g :=
  (Eventually.and hf h).mono fun _ hi x hx => hi.2 x (hi.1 x hx)

variable [Fintype I]

lemma place (hg : Valid E g) (he : Large E) (hH : Admissible H) (hs : Equation E H g S w) :
    ∃ F, Large F ∧ Refines F E ∧ Placed F H w S g := by
  obtain ⟨F, hF, hf, ha⟩ := hg.full he hH
  refine ⟨F, hF, hf, ?_⟩
  filter_upwards [ha, hs.shrink hf] with i ha hs x hx
  exact realized_of_theta (ha x hx) (hs x hx)

abbrev TestEvent (w : Finset I → Label X I) :=
  ∀ i x, Ω (X.P i) i (values w i x) → Prop

def Rich (E : Event X I) {w : Finset I → Label X I} (Z : TestEvent w) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ᶠ i in U, ∀ x, E i x →
    α ≤ avg (TensorTest.family (tests (X.P i) i (values w i x))).p (fun ω => mark (Z i x ω))

variable {Z Y : TestEvent w}

lemma Rich.shrink (h : Rich E Z) (hf : Refines F E) : Rich F Z := by
  obtain ⟨α, hα, hm⟩ := h
  exact ⟨α, hα, (Eventually.and hf hm).mono fun _ hi x hx => hi.2 x (hi.1 x hx)⟩

lemma Rich.weaken (h : Rich E Z) (hy : ∀ i x ω, Z i x ω → Y i x ω) : Rich E Y := by
  obtain ⟨α, hα, hm⟩ := h
  refine ⟨α, hα, ?_⟩
  filter_upwards [hm] with i hi x hx
  exact (hi x hx).trans (avg_mono (TensorTest.family (tests (X.P i) i (values w i x))).law
    (fun ω => Fusion.mark_mono (hy i x ω)))

lemma Rich.realize (h : Rich E Z) (he : Large E) : ∃ i x ω, Z i x ω := by
  obtain ⟨α, hα, hm⟩ := h
  obtain ⟨i, x, hi⟩ := he.exists hm
  refine ⟨i, x, ?_⟩
  by_contra! hn
  simp [avg, hn] at hi
  exact hα.not_ge hi

def colour (D : Source X) (H : Region X) (V : Finset (Finset I))
    (w g : Finset I → Label X I) (i : ℕ) (x : Input X I i)
    (ω : Ω (X.P i) i (values w i x)) (e : Finset I) : ℂ :=
  phase (scalar (D i) i (H i) (values w i x) (parts V e) (g e i x) ω)

def live (D : Source X) (H : Region X) (V S : Finset (Finset I))
    (w g : Finset I → Label X I) : TestEvent w :=
  fun i x ω => ∀ e ∈ S, scalar (D i) i (H i) (values w i x) (parts V e) (g e i x) ω ≠ 0

lemma initial_rich (D : Source X) {V : Finset (Finset I)} {g : Finset I → Label X I}
    (hr : ∀ e ∈ S, Placed E H w (parts V e) (g e))
    (hg : ∀ e ∈ S, Supported E (g e)) :
    Rich E (live D H V S w g) := by
  let ε : ℝ := 1 / (2 * (S.card + 1 : ℝ))
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : (1 : ℝ) / 2 ≤ 1 - S.card * ε := by
    have hh : 2 * (S.card + 1 : ℝ) * ε = 1 := mul_div_cancel₀ _ (by positivity)
    linarith only [hε, hh]
  obtain ⟨N, u, _, h⟩ := uniform_tests (Finset I) hε
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [(eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop,
    (eventually_all_finset S).mpr hr, (eventually_all_finset S).mpr hg] with i hi hr hg x hx
  exact hε'.trans (initial (D i) S (parts V) (values g i x) (fun e he => hr e he x hx)
    (fun e he => ((X.atIndex i).supp _).mp (hg e he x hx)) (h i hi (X.P i) (values w i x)))

end LogRank.GroupTests
