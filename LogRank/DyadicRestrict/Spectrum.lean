module
public import LogRank.DyadicRestrict.Spec

/-!
# Frequency support and the average mass of a restricted coefficient
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [Fintype G] in
lemma char_binary (hG : ∀ x : G, x+x = 0) (a : AddChar G ℂ) : a+a = 0 := by
  ext x
  rw [AddChar.add_apply,← AddChar.map_add_eq_mul,hG]
  simp

omit [Fintype G] in
lemma subgroup_binary (hG : ∀ x : G, x+x = 0) (H : AddSubgroup G) (a : H) : a+a = 0 :=
  Subtype.ext (hG a.val)

lemma freq_binary (hG : ∀ x : G, x+x = 0) (f : G → Bool) (a : freq f) : a+a = 0 :=
  subgroup_binary (char_binary hG) _ a

theorem generates_spectrum (f : G → Bool) : Generates (spectrum f) := by
  let V := AddSubgroup.closure {a | 0 < spectrum f a}
  have hm : freq f ≤ V.map (freq f).subtype := by
    change AddSubgroup.closure (↑(support f) : Set (AddChar G ℂ)) ≤ _
    rw [AddSubgroup.closure_le]
    intro a ha
    let b : freq f := ⟨a,mem_freq ha⟩
    exact ⟨b,AddSubgroup.subset_closure ((spectrum_pos_iff f b).mpr ha), rfl⟩
  refine top_unique fun a _ => ?_
  obtain ⟨b,hb,he⟩ := hm a.property
  exact (show b = a from Subtype.ext he) ▸ hb

theorem card_spectrum (f : G → Bool) :
    (univ.filter fun a => 0 < spectrum f a).card ≤ sparsity f :=
  card_le_card_of_injOn Subtype.val (fun a ha => (spectrum_pos_iff f a).mp (mem_filter.mp ha).2)
    Subtype.val_injective.injOn

lemma E_spectrum (f : G → Bool) (u : AddChar G ℂ → ℝ) :
    (spectrum f).E (fun a => u a.val) = ∑ a ∈ support f, ‖coeff f a‖^2 * u a := by
  apply sum_freq f (fun a => ‖coeff f a‖^2 * u a)
  exact fun a ha => by simp [not_ne_iff.mp (mt mem_support.mpr ha)]

lemma E_spectrum_full (f : G → Bool) (u : AddChar G ℂ → ℝ) :
    (spectrum f).E (fun a => u a.val) = ∑ a, ‖coeff f a‖^2 * u a := by
  rw [E_spectrum]
  exact sum_subset (subset_univ _) fun a _ ha => by simp [not_ne_iff.mp (mt mem_support.mpr ha)]

lemma mean_sq (S : Finset (AddChar G ℂ)) (c : AddChar G ℂ → ℂ) :
    (uniform G).E (fun x => ‖∑ a ∈ S, c a * a x‖^2) = ∑ a ∈ S, ‖c a‖^2 := by
  rw [uniform_E,div_eq_iff (by positivity)]
  apply Complex.ofReal_injective
  push_cast
  have hs (a b : AddChar G ℂ) (x : G) :
      conj (c a * a x) * (c b * b x) = (conj (c a) * c b) * (b x * conj (a x)) := by
    rw [map_mul]
    ring
  simp_rw [← Complex.conj_mul',map_sum,sum_mul,mul_sum,hs]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,char_orthogonal]
  rw [sum_eq_single_of_mem a ha]
  · simp
  · intro b _ hb
    simp [hb]

theorem mean_slice_square (f : G → Bool) (H : AddSubgroup G) (b : AddChar H ℂ) :
    (uniform G).E (fun x => ‖coeff (slice f H x) b‖^2) =
      ∑ a ∈ support f with res H a = b, ‖coeff f a‖^2 := by
  simp_rw [coeff_slice]
  exact mean_sq _ _

theorem mean_slice (f : G → Bool) (H : AddSubgroup G) (g : AddChar H ℂ → ℝ) :
    (uniform G).E (fun x => (spectrum (slice f H x)).E (fun b => g b.val)) =
      (spectrum f).E (fun a => g (res H a.val)) := by
  simp_rw [E_spectrum_full _ g]
  rw [E_sum, E_spectrum f (fun a => g (res H a)), ← sum_fiberwise _ (res H)]
  refine sum_congr rfl fun b _ => ?_
  rw [E_mul_right,mean_slice_square,sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

end LogRank.Dyadic
