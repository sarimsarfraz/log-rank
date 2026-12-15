module
public import LogRank.MixedAnd.Core

/-!
# Sending a public restriction

An extra message stands for passing every test. The receiver may
work with a public superset of the inputs consistent with a message.
-/
@[expose] public section
noncomputable section
namespace LogRank.MixedAnd
open Finset Fractional
open scoped Classical

variable {I X Y J : Type} {U : Finset X} {V : Finset Y} {f : X → Y → Bool}
  {n b : ℕ}

theorem send (E : Finset J) (S : J → Finset X) {U' : Finset X}
    (hc : E.card < 2^b)
    (h : ∀ x ∈ U, x ∈ U' ∨ ∃ j ∈ E, x ∈ S j)
    (hj : ∀ j ∈ E, On f (S j) V n) (hu : On f U' V n) :
    On f U V (n+b) := by
  let R : Option E → Finset X
    | none => U'
    | some j => S j.val
  have hex (x : X) : ∃ j : Option E, x ∈ U → x ∈ R j := by
    by_cases hx : x ∈ U
    · rcases h x hx with hs | ⟨j,hj,hs⟩
      · exact ⟨none,fun _ => hs⟩
      exact ⟨some ⟨j,hj⟩,fun _ => hs⟩
    exact ⟨none,fun h' => (hx h').elim⟩
  choose i hi using hex
  have he (j : Option E) : On f (R j) V n := by
    cases j with
    | none => exact hu
    | some j => exact hj _ j.property
  refine (On.alice i (fun j => (he j).restrict ?_ Subset.rfl)).mono ?_
  · intro x hx
    obtain ⟨hu,rfl⟩ := mem_filter.mp hx
    exact hi x hu
  apply Nat.add_le_add_left
  apply Nat.clog_le_of_le_pow
  rw [Fintype.card_option,Fintype.card_coe]
  exact hc

def cut (P : J → X → Prop) (U : Finset X) (j : J) := U.filter (P j)

/-- In each round, drop every input lying in a publicly named
restriction of small mass, relative to the preceding round. -/
def remain (U : Finset X) (E : Finset J) (P : J → X → Prop) (large : Finset X → Prop) :
    ℕ → Finset X
  | 0 => U
  | r+1 => (remain U E P large r).filter fun x =>
      ∀ j ∈ E, P j x → large (cut P (remain U E P large r) j)

section Delete
variable (E : Finset J) (P : J → X → Prop) (large : Finset X → Prop)

lemma remain_le (r : ℕ) : remain U E P large r ⊆ U := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih => rw [remain]; exact (filter_subset ..).trans ih

lemma cut_le (r : ℕ) (j : J) : cut P (remain U E P large r) j ⊆ U :=
  (filter_subset ..).trans (remain_le E P large _)

lemma survive {r : ℕ} {x : X} {j : J} (hx : x ∈ remain U E P large (r+1))
    (hj : j ∈ E) (hp : P j x) : large (cut P (remain U E P large r) j) := by
  rw [remain] at hx
  exact (mem_filter.mp hx).2 _ hj hp

private lemma deleted (r : ℕ) {x : X} (hx : x ∈ U) (hn : x ∉ remain U E P large r) :
    ∃ i ∈ range r, ∃ j ∈ E, x ∈ cut P (remain U E P large i) j ∧
      ¬large (cut P (remain U E P large i) j) := by
  induction r with
  | zero => exact (hn hx).elim
  | succ r ih =>
    by_cases hr : x ∈ remain U E P large r
    · rw [remain,mem_filter] at hn
      have h := not_and.mp hn hr
      push Not at h
      obtain ⟨j,hj,hp,hl⟩ := h
      exact ⟨r,mem_range.mpr (Nat.lt_succ_self _),j,hj,mem_filter.mpr ⟨hr,hp⟩,hl⟩
    obtain ⟨i,hi,h⟩ := ih hr
    exact ⟨i,range_mono (Nat.le_succ _) hi,h⟩

theorem send_deleted {r : ℕ} (hc : r * E.card < 2^b)
    (hempty : ¬(remain U E P large r).Nonempty)
    (h : ∀ u ⊆ U, ¬large u → On f u V n) : On f U V (n+b) := by
  let S (j : ℕ × J) := cut P (remain U E P large j.1) j.2
  let B := (range r ×ˢ E).filter fun j => ¬large (S j)
  refine send B S (U' := ∅) ?_ ?_ ?_ ⟨_,.leaf false n,by simp⟩
  · refine (card_filter_le ..).trans_lt ?_
    rwa [card_product,card_range]
  · intro x hx
    obtain ⟨i,hi,j,hj,hx,hl⟩ := deleted E P large r hx (fun hx' => hempty ⟨x,hx'⟩)
    exact .inr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,hl⟩,hx⟩
  intro j hj
  exact h _ (cut_le E P large _ _) (mem_filter.mp hj).2

end Delete

section Probes
variable [DecidableEq I] (P : X → Finset I) (Q : Y → Finset I) (D : Finset (Finset I))

def fail (P : X → Finset I) (U : Finset X) (s : Finset I) := U.filter fun x => ¬ s ⊆ P x

lemma pass_or_fail (x : X) (hx : x ∈ U) :
    x ∈ active P U (D.biUnion id) ∨ ∃ s ∈ D, x ∈ fail P U s := by
  by_cases hp : ∀ s ∈ D, s ⊆ P x
  · exact .inl (mem_active.mpr ⟨hx,biUnion_subset_iff_forall_subset.mpr hp⟩)
  push Not at hp
  obtain ⟨s,hs,hn⟩ := hp
  exact .inr ⟨s,hs,mem_filter.mpr ⟨hx,hn⟩⟩

theorem probe (hc : D.card < 2^b)
    (hf : ∀ s ∈ D, ∀ u ⊆ U, ∀ v ⊆ V, (∀ x ∈ u, ∀ y ∈ v, ¬(s ⊆ P x ∧ s ⊆ Q y)) →
      On f u v n)
    (hp : On f (active P U (D.biUnion id)) (active Q V (D.biUnion id)) n) :
    On f U V (n + 2*b) := by
  rw [two_mul,← Nat.add_assoc]
  refine send D (fail P U) hc (pass_or_fail P D) ?_ ?_
  · intro s hs
    refine (hf s hs _ (filter_subset ..) V Subset.rfl ?_).mono (Nat.le_add_right ..)
    exact fun _ hx _ _ h => (mem_filter.mp hx).2 h.1
  apply On.flip (f := fun y x => f x y)
  refine send D (fail Q V) hc (pass_or_fail Q D) ?_ hp.flip
  intro s hs
  refine (hf s hs _ (active_le ..) _ (filter_subset ..) ?_).flip
  exact fun _ _ _ hy h => (mem_filter.mp hy).2 h.2

end Probes
end LogRank.MixedAnd
