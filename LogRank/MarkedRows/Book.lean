module
public import LogRank.MarkedRows.Record
public import LogRank.MarkedRows.Counts
public import LogRank.MarkedRows.ShortList

/-!
# One list book for all output positions

The conditional list on the event of a specified parent set depends
only on the letters there. A graph of marked input slots gives exactly
these data. The one-output law is the same at every position.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open Stretched (small sets mem_sets prob_or prob_mono_on prob_union_le good absorb_exp)
open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [AddCommMonoid A]
  {η : Law A} {K L : ℝ} {d D : ℕ}

lemma uniform_index (η : Law A) (j k : I) (P : (I → A) → A → Prop) :
    (draw η I).prob (fun t => P t.1 (t.2 j)) = (draw η I).prob (fun t => P t.1 (t.2 k)) := by
  let f (x : I → A) a := @ite ℝ (P x a) (Classical.propDecidable _) 1 0
  rw [prob_E,prob_E]
  exact (E_p η j f).trans (E_p η k f).symm

lemma set_list (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d)
    (s : Finset I) (hcard : s.card ≤ D) :
    ∃ C : (I → A) → Finset A,
      (∀ x y, (∀ i ∈ s, x i = y i) → C x = C y) ∧
      (∀ x, ((C x).card:ℝ) ≤ exp (L/10)) ∧
      ∀ j : I, (draw η I).prob (fun t =>
        J η K t.1 (t.2 j) = s ∧ t.2 j ∉ C t.1) ≤ exp (-2*L) := by
  let μ := draw η I
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) h.n_two)
  let R := good η K d (@Prod.fst (I → A) (I → A)) Prod.snd
  let E (t : (I → A) × (I → A)) := J η K t.1 (t.2 k) = s ∧ R t
  have hw (x) (hx : 0 < μ x) (he : E x) (i : I) (hi : i ∉ s) :
      weak μ Prod.fst (fun t => t.2 k) K i x :=
    (erase_weak K i k hx).mpr (he.1.symm ▸ hi)
  have ht : 1 ≤ L/20 := by linarith only [h.L1]
  have ht' : L/20 ≤ log K/10 := by linarith only [h.KL,h.L1]
  have hp : 1000 * d * log (2 * (↑(max 1 s.card):ℝ)) ≤ L/20/2 := by
    have hd : 1 ≤ D := Nat.one_le_cast.mp h.D1
    have he := log_le_log (show 0 < 2 * ((max 1 s.card:ℕ):ℝ) by positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (max_le hd hcard)) (by norm_num))
    have hl := he.trans (log_le_sub_one_of_pos (by linarith only [h.D1]))
    have hh := congrArg (fun z : ℝ => z * D) h.dD
    linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg d),hh,h.d1,h.hL,sq_nonneg (D:ℝ)]
  obtain ⟨book,hb',he⟩ := (short_observations hb (coupling η I) h.hk h.size E s k
    (fun _ _ h => h.2) hw ht ht' hp).2
  let C (x : I → A) := book (view id s x)
  refine ⟨C,?_,fun _ => (hb' _).trans_eq (congrArg exp (by ring)),fun j => ?_⟩
  · exact fun _ _ he => congrArg book (funext fun i => he i i.property)
  rw [uniform_index η j k (fun x a => J η K x a = s ∧ a ∉ C x)]
  have hi : μ.prob (fun t => ¬ R t) ≤ exp (-10*L) :=
    (irregular_bound (coupling η I) h.hk hs).trans h.irregular
  refine (μ.prob_mono ?_).trans (((prob_or _ _ _).trans
    (add_le_add (he.trans h.threshold) hi)).trans ?_)
  · exact fun _ ht => if h : R _ then Or.inl ⟨⟨ht.1,h⟩,ht.2⟩ else Or.inr h
  rw [← two_mul]
  exact absorb_exp (by linarith only [h.L1])

structure Indexed (η : Law A) (K L : ℝ) (D : ℕ)
    (book : Finset (I × A) → Finset A) : Prop where
  card : ∀ U, ((book U).card:ℝ) ≤ exp (L/10)
  size : ∀ w, listed book w → w.2.card ≤ D
  miss : ∀ s : Finset I, s.card ≤ D → ∀ j : I,
    (draw η I).prob (fun t => J η K t.1 (t.2 j) = s ∧
      t.2 j ∉ book (graph s t.1)) ≤ exp (-2*L)

theorem indexed_book (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d) :
    ∃ book, Indexed (I := I) η K L D book := by
  have ex (s : Finset I) : ∃ C : (I → A) → Finset A,
      (∀ x y, (∀ i ∈ s, x i = y i) → C x = C y) ∧
      (∀ x, ((C x).card:ℝ) ≤ exp (L/10)) ∧
      (s.card ≤ D → ∀ j : I, (draw η I).prob (fun t =>
        J η K t.1 (t.2 j) = s ∧ t.2 j ∉ C t.1) ≤ exp (-2*L)) := by
    by_cases hc : s.card ≤ D
    · obtain ⟨C,h₁,h₂,h₃⟩ := set_list h hs hb s hc
      exact ⟨C,h₁,h₂,fun _ => h₃⟩
    exact ⟨fun _ => ∅,fun _ _ _ => rfl,by simp [(exp_pos _).le],fun h => (hc h).elim⟩
  choose C hC hcard herr using ex
  let V (U : Finset (I × A)) (z : Finset I × (I → A)) := z.1.card ≤ D ∧ graph z.1 z.2 = U
  let book (U : Finset (I × A)) :=
    if he : ∃ z, V U z then C he.choose.1 he.choose.2 else ∅
  have hg (s : Finset I) (hs : s.card ≤ D) (x : I → A) : book (graph s x) = C s x := by
    have he : ∃ z, V (graph s x) z := ⟨(s,x),hs,rfl⟩
    rw [show book (graph s x) = _ from dite_eq_left he]
    obtain ⟨he',ha⟩ := of_graph_eq he.choose_spec.2
    exact (hC _ _ x ha).trans (congrArg (fun u => C u x) he')
  refine ⟨book,fun U => ?_,fun w hw => ?_,fun s hs j => ?_⟩
  · unfold book
    split
    · exact hcard _ _
    simp [(exp_pos _).le]
  · by_cases he : ∃ z, V w.2 z
    · rw [← he.choose_spec.2,graph_card]
      exact he.choose_spec.1
    simp only [listed,book,dite_eq_right he,notMem_empty] at hw
  · simp_rw [hg s hs]
    exact herr s hs j

namespace Indexed
variable {book : Finset (I × A) → Finset A}

theorem listed_error (h : Scale d D (Fintype.card I) K L)
    (hs : small η K d) (hb : MonoidHeat.ShortBound η K d)
    (hc : Indexed η K L D book) (j : I) :
    (draw η I).prob (fun t => ¬ listed book (record η K D t j)) ≤ exp (-L/4) := by
  let μ := draw η I
  let P (s : Finset I) (t : (I → A) × (I → A)) :=
    J η K t.1 (t.2 j) = s ∧ t.2 j ∉ book (graph s t.1)
  have hu := prob_union_le μ (sets I D) P (fun s hs => hc.miss s ((mem_sets _).mp hs) j)
  have hv : (↑(sets I D).card:ℝ) * exp (-2*L) ≤ exp (-L/3) := by
    refine (mul_le_mul_of_nonneg_right (sets_card h) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith only [h.L1]
  have hm := MarkedRows.few_J h hs (short_to_weak hb) j
  refine (μ.prob_mono ?_).trans (((prob_or _ _ _).trans (add_le_add hm (hu.trans hv))).trans ?_)
  · intro t ht
    refine or_iff_not_imp_left.mpr fun ha => ?_
    have he := le_of_not_gt ha
    refine ⟨_,(mem_sets _).mpr he,rfl,?_⟩
    simpa only [listed,record_fst,record_snd,marks_of_le he] using ht
  rw [← two_mul]
  exact absorb_exp (by linarith only [h.L1])

end Indexed
end LogRank.MarkedRows
