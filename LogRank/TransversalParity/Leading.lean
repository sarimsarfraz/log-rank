module

public import LogRank.TransversalParity.Core
public import LogRank.TransversalParity.Layers
public import LogRank.TransversalParity.TwoAdicSpec

/-!
# Leading residues in a weighted cone and separation of top energy
-/

@[expose] public section
noncomputable section
namespace LogRank.Transversal
open Finset
open scoped Classical

variable {I X : Type}

open Energy Triple Adjacent

variable [Fintype I] {a : I → Fin 3 → X} {b : Finset X → ℤ}
  {p : ℤ} {V : Finset X}

lemma Pattern.dvd (h : Pattern a b p) {U : Finset X} (hs : U ⊆ ground a)
    (hd : U.card = Fintype.card I) : p ∣ b U := by
  have hp := (dvd_mul_left p 2).trans (h U hs hd)
  split at hp
  · exact (dvd_sub_left (dvd_refl _)).mp hp
  simpa using hp

lemma Pattern.big (h : Pattern a b p) (ha : Function.Injective (Function.uncurry a))
    (U : Finset X) (hu : U ∈ full a) : p^2 ≤ b U ^ 2 := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  have hh := h _ (word_sub _ x) (word_card ha _)
  rw [ite_eq_left (show ∃ y, word a x = word a y from ⟨x,rfl⟩)] at hh
  obtain ⟨z,hz⟩ := hh
  rw [show b (word a x) = (2*z+1)*p by linear_combination hz,mul_pow]
  have he : 1 ≤ (2*z+1)^2 := by
    have := sq_pos_of_ne_zero (show 2*z+1 ≠ 0 by omega)
    omega
  exact le_mul_of_one_le_left (sq_nonneg _) he

lemma Pattern.even (h : Pattern a b p) (hp : 2 ∣ p)
    (hb : BitPolynomial (ground a) b (Fintype.card I)) (V : Finset X) :
    (2:ℤ) ∣ scaled (ground a) b (Fintype.card I) V := by
  have he : oddTerms (ground a) b (Fintype.card I) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro U hu
    obtain ⟨hu,hn⟩ := mem_filter.mp hu
    obtain ⟨hs,hd⟩ := mem_powersetCard.mp hu
    exact hn (hp.trans (h.dvd hs hd))
  simpa [he,extensions] using hb.parity V

lemma split_budget [Nonempty I] (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I))
    (h : ∀ U ∈ full a, p^2 ≤ b U ^ 2) :
    mass (ground a) (Fintype.card I) (scaled (ground a) b (Fintype.card I)) +
       3 ^ Fintype.card I * p^2 ≤ 4 ^ (Fintype.card I - 1) := by
  let d := Fintype.card I
  let z := scaled (ground a) b d
  let H := lower (ground a) d
  have hd : 1 ≤ d := Fintype.card_pos
  have hs (U) (hu : U ∈ full a) : U ⊆ ground a ∧ U.card = d := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact ⟨word_sub a _,word_card ha _⟩
  have hD : Disjoint H (full a) := disjoint_left.mpr fun U hu ht =>
    (mem_filter.mp hu).2.2.ne (hs U ht).2
  have hU : H ∪ full a ⊆ (ground a).powerset.filter Finset.Nonempty := by
    intro U hu
    refine mem_filter.mpr ?_
    rcases mem_union.mp hu with hu|hu
    · exact ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩
    exact ⟨mem_powerset.mpr (hs U hu).1,card_pos.mp (by rw [(hs U hu).2]; exact hd)⟩
  calc
    _ = ∑ U ∈ H, z U^2 + ∑ _ ∈ full a, p^2 := by
      rw [sum_const,nsmul_eq_mul,full_card ha,Nat.cast_pow,Nat.cast_ofNat]
      rfl
    _ ≤ ∑ U ∈ H, z U^2 + ∑ U ∈ full a, z U^2 := by
      refine add_le_add le_rfl (sum_le_sum fun U hu => ?_)
      rw [show z U = b U from hb.normalized.high (hs _ hu).1 (hs _ hu).2]
      exact h _ hu
    _ = ∑ U ∈ H ∪ full a, z U^2 := (sum_union hD).symm
    _ ≤ ∑ U ∈ (ground a).powerset with U.Nonempty, z U^2 :=
      sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := hb.normalized.budget hd

lemma Pattern.moment (h : Pattern a b p) (ha : Function.Injective (Function.uncurry a))
    (hb : BitPolynomial (ground a) b (Fintype.card I)) (hv : V ∈ family a)
    (f : ℕ → ℤ) (hf : f (Fintype.card I) = 1)
    (hl : ∀ k, V.card ≤ k → k < Fintype.card I → (2*p) ∣ f k * 2^(Fintype.card I-k)) :
    2*p ∣ (∑ T ∈ cone (ground a) V,
      f T.card * (2^(Fintype.card I-T.card)*b T)) - p := by
  let g (T : Finset X) := if T ∈ full a then p else 0
  have hg : 2*p ∣ (∑ T ∈ cone (ground a) V, g T) - p := by
    have hc : (cone (ground a) V).filter (· ∈ full a) =
        (full a).filter (fun U => V ⊆ U) := by
      ext U
      simp only [cone,mem_filter,mem_powerset]
      refine ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨?_,h.2⟩,h.1⟩⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp h.1
      exact word_sub _ _
    unfold g
    rw [← sum_filter,hc,sum_const,nsmul_eq_mul]
    obtain ⟨k,hk⟩ := odd_extensions ha hv
    unfold extensions at hk
    rw [hk]
    refine ⟨k,?_⟩
    push_cast
    ring
  apply (dvd_sub_left hg).mp
  rw [sub_sub_sub_cancel_right,← sum_sub_distrib]
  refine dvd_sum fun T ht => ?_
  obtain ⟨hs,hv⟩ := mem_filter.mp ht
  have hs' := mem_powerset.mp hs
  by_cases hd : T.card = Fintype.card I
  · have he : g T = (if ∃ x, T = word a x then p else 0) := by
      simp [g,full,eq_comm]
    rw [he,hd,hf,Nat.sub_self,pow_zero,one_mul,one_mul]
    exact h T hs' hd
  have hg0 : g T = 0 := ite_eq_right (by
    intro ht
    obtain ⟨x,_,rfl⟩ := mem_image.mp ht
    exact hd (word_card ha x))
  rw [hg0,sub_zero,← mul_assoc]
  by_cases hz : b T = 0
  · simp [hz]
  exact dvd_mul_of_dvd_left (hl T.card (card_le_card hv) (lt_of_le_of_ne (hb.2 T hs' hz) hd)) _

#print axioms split_budget
#print axioms Pattern.moment

end LogRank.Transversal
