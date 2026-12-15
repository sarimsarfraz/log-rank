module
public import LogRank.InverseProduct.Rank

/-! Conjugation transports nonzero coefficient matrices between active idempotents. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct
open Finset
open scoped Classical Pointwise

variable {S : Type} [Monoid S] [StarMul S] [IsInverse S] [Fintype S]


variable (f : S → Bool)

lemma block_push (x : S) {a : Idem S} (ha : a ≤ src x) (u v : S) :
    block f (push x a) (u*star x) (x*v) = block f a u v := by
  apply triangular_unique (fun b => block f (push x b) (u*star x) (x*v))
    (fun b => block f b u v) a
  intro d hd
  have hs := hd.trans ha
  have h₁ : ∑ b ∈ below d, block f (push x b) (u*star x) (x*v) =
      ∑ b ∈ below (push x d), block f b (u*star x) (x*v) := by
    apply sum_bij (fun b _ => push x b)
    · exact fun _ hb => mem_below.mpr (push_mono x (mem_below.mp hb))
    · intro b hb c hc he
      exact push_injective x ((mem_below.mp hb).trans hs) ((mem_below.mp hc).trans hs) he
    · intro b hb
      have hl := mem_below.mp hb
      have hm := push_mono (star x) hl
      rw [push_back,inf_eq_left.mpr hs] at hm
      refine ⟨push (star x) b,mem_below.mpr hm,?_⟩
      have ht := push_back (star x) b
      rw [star_star,src_star,inf_eq_left.mpr (hl.trans (push_le _ _))] at ht
      exact ht
    · exact fun _ _ => rfl
  have h₂ : star x * (push x d).val * x = d.val := by
    have h := push_val (star x) (push x d)
    rw [push_back,inf_eq_left.mpr hs,star_star] at h
    exact h.symm
  rw [h₁,block_sum,block_sum,← mul_assoc,mul_assoc u,mul_assoc u,h₂]

lemma active_push (x : S) {a : Idem S} (ha : a ≤ src x) (h : a ∈ active f) :
    push x a ∈ active f := by
  obtain ⟨u,v,huv⟩ := (mem_active f).mp h
  exact (mem_active f).mpr ⟨u*star x,x*v,by rw [block_push f x ha];exact huv⟩

def labels (d : Idem S) := (active f).filter (· ≤ d)

lemma mem_labels {a d : Idem S} : a ∈ labels f d ↔ a ∈ active f ∧ a ≤ d :=
  mem_filter

lemma label_count (d : Idem S) : (labels f d).card ≤ (table f).rank :=
  (card_filter_le _ _).trans (card_active f)

lemma label_rank (d : Idem S) :
    ∑ a ∈ labels f d, (block f a).rank ≤ (table f).rank :=
  (sum_le_sum_of_subset (subset_univ _)).trans_eq (sum_rank f)

lemma expansion (d : Idem S) (Z : Finset (Idem S)) (x y : S) :
    sign (f (x * (d ⊓ meet Z).val * y)) =
      ∑ a ∈ labels f d, if key a ⊆ Z then block f a x y else 0 := by
  rw [← block_sum,← sum_filter]
  symm
  apply sum_subset
  · intro a ha
    obtain ⟨ha,hz⟩ := mem_filter.mp ha
    exact mem_below.mpr (_root_.le_inf ((mem_labels f).mp ha).2 (key_iff.mp hz))
  intro a ha hn
  obtain ⟨hd,hz⟩ := le_inf_iff.mp (mem_below.mp ha)
  by_contra h
  exact hn (mem_filter.mpr ⟨(mem_labels f).mpr ⟨(mem_active f).mpr ⟨x,y,h⟩,hd⟩,
    key_iff.mpr hz⟩)

end LogRank.InverseProduct

