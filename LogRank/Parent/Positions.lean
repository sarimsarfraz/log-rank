module

public import LogRank.Parent.Decode
public import LogRank.Parent.Table

/-! Distinct position tuples differ in an essential coordinate. Conditionally
on the filler table, each erroneous proposal gives a deterministic predictor
that omits such a coordinate. This bounds collisions without imposing any
independence inside the coupling. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Parent

variable {A I R : Type} [DecidableEq I] [DecidableEq R]

/-- Only the positions in the essential columns need be varied. -/
def pos (r₀ : R) (J : Finset I) (u : J → R) : I → R :=
  fun j => if hj : j ∈ J then u ⟨j, hj⟩ else r₀

omit [DecidableEq R] in
lemma pos_sep (r₀ : R) (J : Finset I) {u v : J → R} (h : v ≠ u) :
    ∃ j ∈ J, pos r₀ J v j ≠ pos r₀ J u j := by
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬∀ j, v j = u j from fun he => h (funext he))
  exact ⟨j, j.2, by simpa [pos, j.2] using hj⟩

omit [DecidableEq I] in
lemma read_omits (s t : I → R) {j : I} (h : t j ≠ s j)
    (T : R → I → A) (x y : I → A) (he : ∀ i, i ≠ j → x i = y i) :
    read t (hide s x T) = read t (hide s y T) := by
  funext i
  by_cases hij : i = j
  · simp [read, hide, hij, h]
  · simp [read, hide, he i hij]

variable [Fintype I] [Fintype R] [Fintype A]
variable {ν : A → ℝ} {μ : (I → A) → (I → A) → ℝ} {B δ : ℝ} {K : ℕ}

/-- A draw of the coupling and an independent table of fillers. -/
def experiment (μ : (I → A) → (I → A) → ℝ) (ν : A → ℝ) :
    ((I → A) × (I → A)) × (R → I → A) → ℝ :=
  fun e => joint μ e.1 * tableLaw ν e.2

lemma law_experiment (hμ : IsLaw (joint μ)) (hν : IsLaw ν) :
    IsLaw (experiment (R := R) μ ν) := by
  have hw := law_table (I := I) (R := R) hν
  refine ⟨fun e => mul_nonneg (hμ.1 e.1) (hw.1 e.2), ?_⟩
  simp only [experiment, Fintype.sum_prod_type, ← mul_sum, hw.2, mul_one]
  simpa only [joint, Fintype.sum_prod_type] using hμ.2

lemma avg_experiment (μ : (I → A) → (I → A) → ℝ) (ν : A → ℝ)
    (F : ((I → A) × (I → A)) × (R → I → A) → ℝ) :
    avg (experiment μ ν) F =
      avg (joint μ) (fun w => avg (tableLaw ν) (fun T => F (w,T))) :=
  avg_pair (joint μ) (tableLaw ν) (fun w T => F (w, T))

lemma hidden_dom (hν : IsLaw ν) (hx : ∀ x, left μ x ≤ B * iid ν x)
    (s : I → R) (F : (R → I → A) → ℝ) (hF : ∀ T, 0 ≤ F T) :
    avg (experiment μ ν) (fun e => F (hide s e.1.1 e.2)) ≤ B * avg (tableLaw ν) F := by
  rw [avg_experiment, avg_left μ (fun x => avg (tableLaw ν) (fun T => F (hide s x T))),
    ← avg_hide hν s F]
  exact avg_dom hx fun _ => avg_nonneg (law_table hν) fun _ => hF _

/-- Guessing from all but a designated coordinate has small success probability. -/
def Hard (μ : (I → A) → (I → A) → ℝ) (i : I) (J : Finset I) (δ : ℝ) : Prop :=
  ∀ j ∈ J, ∀ h : (I → A) → A,
    (∀ x x', (∀ i, i ≠ j → x i = x' i) → h x = h x') →
    (∑ x, ∑ y, if h x = y i then μ x y else 0) ≤ δ

lemma collision_le (hν : IsLaw ν) (i : I) (g : (I → A) → A)
    (hg : ∀ x y, μ x y ≠ 0 → g x = y i)
    (J : Finset I) (hh : Hard μ i J δ) (s t : I → R)
    (hsep : ∃ j ∈ J, t j ≠ s j) :
    avg (experiment μ ν) (fun e =>
      mark (g (read t (hide s e.1.1 e.2)) = g (read s (hide s e.1.1 e.2)))) ≤ δ := by
  obtain ⟨j, hj, hne⟩ := hsep
  rw [avg_experiment, avg_comm, ← avg_const (law_table (I := I) (R := R) hν) δ]
  apply avg_mono (law_table hν)
  intro T
  let f : (I → A) → A := fun x => g (read t (hide s x T))
  have h := hh j hj f (fun x y he => congrArg g (read_omits s t hne T x y he))
  calc
    _ = avg (joint μ) (fun w => mark (f w.1 = w.2 i)) := by
      apply avg_congr
      intro w hw
      rw [read_hide, hg _ _ hw]
    _ ≤ δ := by simpa [avg, joint, Fintype.sum_prod_type, mark, mul_ite] using h

lemma positions_bound [AddCommGroup A] (hν : IsLaw ν) (hμ : IsLaw (joint μ))
    (hB : 0 ≤ B) (hx : ∀ x, left μ x ≤ B * iid ν x)
    (i : I) (g : (I → A) → A) (hg : ∀ x y, μ x y ≠ 0 → g x = y i)
    (J : Finset I) (hδ : 0 ≤ δ) (hsize : (Fintype.card R : ℝ) ^ J.card * δ ≤ 1 / 4)
    (hh : Hard μ i J δ) (r₀ : R) (L : A → Finset A) (hcard : ∀ a, (L a).card ≤ K)
    (hmiss : ∀ s : I → R, avg (joint μ) (fun w => avg (tableLaw ν) (fun T =>
      mark (w.2 i ∉ L (total (hide s w.1 T))))) ≤ 1 / 2) :
    (Fintype.card R : ℝ) ^ J.card * (1 / 4) ≤ B * K := by
  have hcnt : (Fintype.card (J → R) : ℝ) = (Fintype.card R : ℝ) ^ J.card := by
    simp only [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  rw [← hcnt] at hsize ⊢
  apply decode_bound (law_experiment hμ hν) (law_table hν)
    (fun u e => hide (pos r₀ J u) e.1.1 e.2)
    (fun T => L (total T)) (fun T u => g (read (pos r₀ J u) T))
    hB (fun u => hidden_dom hν hx (pos r₀ J u)) (fun T => hcard (total T)) hδ hsize
  · intro u
    rw [avg_experiment]
    refine le_trans (le_of_eq (avg_congr ?_)) (hmiss (pos r₀ J u))
    intro w hw
    apply avg_ext
    intro T
    rw [read_hide, hg _ _ hw]
  · intro u v hv
    exact collision_le hν i g hg J hh _ _ (pos_sep r₀ J hv)

end LogRank.Parent
