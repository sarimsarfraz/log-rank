module
public import LogRank.Closure.Repartition

/-!
# Simultaneous finite closure

First refine the positive event to maximize the number of available edges.
New witnesses can then be aligned with the already chosen representatives.
Process all disjoint pairs by finite induction. Every strict refinement has
a positive *uniform* lower bound, which is allowed to change between steps.
-/
@[expose] public section
noncomputable section
open scoped Classical
open Filter Finset

namespace LogRank.Closure
variable {X : Model} {I : Type} [Fintype I] [DecidableEq I]
variable {k : ℕ} {E F H : Event X I} {Z : Label X I}
variable {e f : Finset I} {S : Finset (Finset I)} {v : Finset I → Label X I}

def family (E : Event X I) (Z : Label X I) (k : ℕ) : Finset (Finset I) :=
  univ.filter fun e => e.card = k ∧ (∀ j ∈ e, Essential E Z j) ∧ ∃ g, Piece E Z e g

@[simp] lemma mem_family :
    e ∈ family E Z k ↔ e.card = k ∧ (∀ j ∈ e, Essential E Z j) ∧ ∃ g, Piece E Z e g :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma family_mono (h : Refines F E) : family E Z k ⊆ family F Z k := by
  intro e he
  obtain ⟨hc,hess,g,hg⟩ := mem_family.mp he
  exact mem_family.mpr ⟨hc, fun j hj => (hess j hj).shrink h, g, hg.shrink h⟩

def Saturated (E : Event X I) (Z : Label X I) (k : ℕ) : Prop :=
  ∀ F, Large F → Refines F E → family F Z k = family E Z k

lemma saturate (he : Large E) (Z : Label X I) (k : ℕ) :
    ∃ F, Large F ∧ Refines F E ∧ Saturated F Z k := by
  let T : Finset (Finset (Finset I)) :=
    univ.filter fun S => ∃ F, Large F ∧ Refines F E ∧ family F Z k = S
  have ht (F) (hF : Large F) (hf : Refines F E) : family F Z k ∈ T :=
    mem_filter.mpr ⟨mem_univ _, F, hF, hf, rfl⟩
  obtain ⟨S, hS, hmax⟩ := T.exists_max_image card ⟨_, ht E he (.refl E)⟩
  obtain ⟨F,hF,hf,rfl⟩ := (mem_filter.mp hS).2
  exact ⟨F,hF,hf,fun H hH hh =>
    (eq_of_subset_of_card_le (family_mono hh) (hmax _ (ht H hH (hh.trans hf)))).symm⟩

def Rewired (E : Event X I) (S : Finset (Finset I)) (v : Finset I → Label X I)
    (e f : Finset I) : Prop :=
  Disjoint e f → ∃ a ∈ S, ∃ b ∈ S, Disjoint a b ∧ a ∪ b = e ∪ f ∧
    Apart E (v e) (v f) (v a) (v b)

omit [Fintype I] in
lemma Rewired.shrink (h : Rewired E S v e f) (hf : Refines F E) : Rewired F S v e f := by
  intro hd
  obtain ⟨a,ha,b,hb,hd',hu,hsep⟩ := h hd
  exact ⟨a,ha,b,hb,hd',hu,hsep.shrink hf⟩

variable [Nonempty I]

lemma rewire (hm : Maximal X k) (hs : Saturated E Z k)
    (hv : ∀ e ∈ family E Z k, Piece E Z e (v e))
    (hF : Large F) (hf : Refines F E) (he : e ∈ family E Z k) (he' : f ∈ family E Z k) :
    ∃ H, Large H ∧ Refines H F ∧ Rewired H (family E Z k) v e f := by
  by_cases hd : Disjoint e f
  · have hess : ∀ j ∈ e ∪ f, Essential F Z j := by
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ((mem_family.mp he).2.1 j hj).shrink hf
      · exact ((mem_family.mp he').2.1 j hj).shrink hf
    obtain ⟨H,A,B,a,b,hH,hh,hd',hu,hA,hB,ha,hb,hsep⟩ :=
      repartition hm hF ((hv e he).shrink hf) ((hv f he').shrink hf)
        (mem_family.mp he).1 (mem_family.mp he').1 hd hess
    have heA : A ∈ family E Z k := by
      rw [← hs H hH (hh.trans hf)]
      exact mem_family.mpr ⟨hA,fun j hj => (hess j (hu ▸ mem_union_left B hj)).shrink hh,a,ha⟩
    have heB : B ∈ family E Z k := by
      rw [← hs H hH (hh.trans hf)]
      exact mem_family.mpr ⟨hB,fun j hj => (hess j (hu ▸ mem_union_right A hj)).shrink hh,b,hb⟩
    obtain ⟨M,hM,hMH,hma⟩ := ha.unique ((hv A heA).shrink (hh.trans hf)) hH
    obtain ⟨N,hN,hNM,hnb⟩ := (hb.shrink hMH).unique
      ((hv B heB).shrink (hMH.trans (hh.trans hf))) hM
    exact ⟨N,hN,(hNM.trans hMH).trans hh,fun _ =>
      ⟨A,heA,B,heB,hd',hu,(hsep.shrink (hNM.trans hMH)).change (hma.shrink hNM) hnb⟩⟩
  · exact ⟨F,hF,.refl F,fun h => (hd h).elim⟩

lemma process (hm : Maximal X k) (he : Large E) (hs : Saturated E Z k)
    (hv : ∀ e ∈ family E Z k, Piece E Z e (v e))
    (P : Finset (Finset I × Finset I)) (hp : P ⊆ family E Z k ×ˢ family E Z k) :
    ∃ F, Large F ∧ Refines F E ∧ ∀ p ∈ P, Rewired F (family E Z k) v p.1 p.2 := by
  induction P using Finset.induction_on with
  | empty => exact ⟨E,he,.refl E,by simp⟩
  | @insert p P _ ih =>
    obtain ⟨F,hF,hf,hall⟩ := ih ((subset_insert _ _).trans hp)
    obtain ⟨ha,hb⟩ := mem_product.mp (hp (mem_insert_self p P))
    obtain ⟨H,hH,hh,hnew⟩ := rewire hm hs hv hF hf ha hb
    refine ⟨H,hH,hh.trans hf,?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hnew
    · exact (hall q hq).shrink hh

/-- The deterministic family exists on a single realization, without any
simultaneous limit over varying sets of coordinates. -/
theorem realize (hm : Maximal X k) (he : Large E) (Z : Label X I) :
    ∃ (S : Finset (Finset I)) (z : Finset I → ℂ),
      family E Z k ⊆ S ∧ (∀ e ∈ S, e.card = k ∧ ‖z e‖ = 1) ∧
      (∀ e ∈ S, ∀ f ∈ S, Disjoint e f →
        ∃ a ∈ S, ∃ b ∈ S, Disjoint a b ∧ a ∪ b = e ∪ f ∧
          1 ≤ ‖z e * z f - z a * z b‖) := by
  obtain ⟨F,hF,hf,hs⟩ := saturate he Z k
  let S := family F Z k
  have hv (e : Finset I) : ∃ g, e ∈ S → Piece F Z e g := by
    by_cases hh : e ∈ S
    · obtain ⟨g,hg⟩ := (mem_family.mp hh).2.2
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0,fun he => (hh he).elim⟩
  choose v hv using hv
  obtain ⟨H,hH,_,hall⟩ := process hm hF hs hv (S ×ˢ S) (by rfl)
  let col (i : ℕ) (x : Input X I i) (e : Finset I) := X.σ i (v e i x)
  have hx : ∀ᶠ i in U, ∀ e ∈ S, ∀ f ∈ S, Disjoint e f → ∀ x, H i x →
      ∃ a ∈ S, ∃ b ∈ S, Disjoint a b ∧ a ∪ b = e ∪ f ∧
        1 ≤ ‖col i x e * col i x f - col i x a * col i x b‖ := by
    refine (eventually_all_finset S).mpr fun e he =>
      (eventually_all_finset S).mpr fun f hf => ?_
    by_cases hd : Disjoint e f
    · obtain ⟨a,ha,b,hb,hd',hu,hsep⟩ := hall (e,f) (mem_product.mpr ⟨he,hf⟩) hd
      exact Eventually.mono hsep fun i hi _ x hx => ⟨a,ha,b,hb,hd',hu,hi x hx⟩
    · exact Eventually.of_forall fun _ h => (hd h).elim
  obtain ⟨i,⟨x,hh⟩,hi⟩ := (hH.eventually_exists.and hx).exists
  exact ⟨S, col i x, family_mono hf, fun e he =>
    ⟨(mem_family.mp he).1, (X.atIndex i).swap.1 _⟩,
    fun e he f hf hd => hi e he f hf hd x hh⟩

end LogRank.Closure
