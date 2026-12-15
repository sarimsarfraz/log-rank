module
public import LogRank.DyadicRectangles.Product
public import LogRank.DyadicSquare.Main

/-!
# Refined short lists and quantitative signed omission
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic.Rectangle
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] {p w : Law G}
    {N T : ℕ} {u v : G → ℝ} {B L : ℝ} {a b c d h : G}

/-- Keep the pairs of small averaged dissipation, before using Jensen. -/
def clean (p w : Law G) (N : ℕ) (h : G) : Finset G :=
  (splits p h).filter fun a => diss w N a (h-a) ≤ 1/128

lemma mem_clean :
    a ∈ clean p w N h ↔ (0 < p a ∧ 0 < p (h-a)) ∧ diss w N a (h-a) ≤ 1/128 := by
  simp only [clean,mem_filter,mem_splits]

lemma edge :
    a ∈ clean p w N (a+b) ↔ (0 < p a ∧ 0 < p b) ∧ diss w N a b ≤ 1/128 := by
  rw [mem_clean,add_sub_cancel_left]

lemma diss_comm (w : Law G) (N : ℕ) (a b : G) : diss w N a b = diss w N b a := by
  have he (q : Law G) : ratio q a b = ratio q b a := by
    ext z
    rw [ratio,ratio,mul_comm (q (z+a)), add_right_comm z a b]
  simp only [diss,decay,he]

lemma reverse (ha : a ∈ clean p w N h) : h-a ∈ clean p w N h := by
  rw [mem_clean,sub_sub_cancel,diss_comm]
  exact ⟨(mem_clean.mp ha).1.symm,(mem_clean.mp ha).2⟩

lemma small (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (h : diss w N a b ≤ 1/128) :
    |k w N a b-1| ≤ 1/2 := by
  have h' : |k w N a b-1|^2 ≤ 1/128 := by rw [sq_abs]; exact (k_le_diss hw hn a b).trans h
  nlinarith only [h']

theorem subset_short (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (h : G) :
    clean p w N h ⊆ shortList p w N h :=
  fun _ ha => mem_shortList.mpr ⟨(mem_clean.mp ha).1,small hw hn (mem_clean.mp ha).2⟩

theorem count (hf : SplitBound p w N B) (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (h : G) :
    ((clean p w N h).card:ℝ) ≤ 4 * B :=
  le_trans (Nat.cast_le.mpr (card_le_card (subset_short hw hn h))) (hf.short_card h)

/-- Among the decompositions of two distinct totals, a rectangle with both pairs of
opposite edges retained cannot occur. -/
theorem no_second (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : a+b=c+d) (hne : a ≠ c) (hab : a ∈ clean p w N (a+b))
    (hcd : c ∈ clean p w N (c+d)) :
    ¬(a ∈ clean p w N (a+d) ∧ c ∈ clean p w N (c+b)) := by
  rintro ⟨had,hcb⟩
  linarith only [diss_obstruction hr hb hw hL hn ht he hne,
    (edge.mp hab).2,(edge.mp hcd).2,(edge.mp had).2,(edge.mp hcb).2]

/-- Every two different retained decompositions of a fixed total have at least
one omitted edge in each of the two crossed pairings. -/
theorem crossed (hr : Regular p w N T L) (hb : ∀ x : G, x+x=0)
    (hw : ∀ x, 0 < w x) (hL : 2 ≤ L) (hn : 1 ≤ N) (ht : 1 ≤ T)
    (he : a+b=c+d) (hne : a ≠ c) (hne' : a ≠ d)
    (hab : a ∈ clean p w N (a+b)) (hcd : c ∈ clean p w N (c+d)) :
    (a ∉ clean p w N (a+d) ∨ c ∉ clean p w N (c+b)) ∧
    (a ∉ clean p w N (a+c) ∨ d ∉ clean p w N (d+b)) := by
  have hdc : d ∈ clean p w N (d+c) := by
    rw [add_comm]
    simpa only [add_sub_cancel_left] using reverse hcd
  exact ⟨not_and_or.mp (no_second hr hb hw hL hn ht he hne hab hcd),
    not_and_or.mp (no_second hr hb hw hL hn ht (he.trans (add_comm _ _)) hne' hab hdc)⟩

def mean (p w : Law G) (N : ℕ) :=
  (tilt p w N).E fun b => (tilt p w N).E fun a => diss w N a b

lemma mean_nonneg (p w : Law G) (N : ℕ) : 0 ≤ mean p w N :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => diss_nonneg _ _ _ _

theorem mean_le (hm : Minimum p w N T (1/L^10))
    (ht : 1 ≤ T) (htop : (topTime N:ℝ) ≤ L)
    (hd : ∀ b, 0 < p b → D w b ≤ 48 * L) :
    mean p w N ≤ 48/L^8 := by
  have hL : 0 < L := lt_of_lt_of_le (Nat.cast_pos.mpr (topTime_pos _)) htop
  refine E_le_of_forall_le _ fun b hb => ?_
  calc
    _ ≤ 1/L^10 * topTime N * D w b := hm.diss_bound ht (by positivity) _
    _ ≤ 1/L^10 * L * (48 * L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left htop (by positivity))
        (hd b (tilt_pos_iff.mp hb)) (D_nonneg hm.pos b) (by positivity)
    _ = _ := by field_simp

theorem omitted (p w : Law G) (N : ℕ) :
    pairMass (tilt p w N) (fun a b => 1/128 < diss w N a b) ≤ 128 * mean p w N := by
  unfold pairMass mean
  rw [← E_mul_left]
  refine E_mono _ fun b _ => ?_
  rw [← E_mul_left]
  refine E_mono _ fun a _ => ?_
  split
  · linarith
  · exact mul_nonneg (by norm_num) (diss_nonneg _ _ _ _)

def correction (w : Law G) (N : ℕ) (a b : G) :=
  if diss w N a b ≤ 1/128 then cutScale (k w N a b) else -1

lemma correction_bound (hw : ∀ x, 0 < w x) (hn : 1 ≤ N) (a b : G) :
    correction w N a b ^ 2 ≤ 128 * diss w N a b := by
  unfold correction
  split
  · have hm := k_le_diss hw hn a b
    linarith only [hm,cutScale_sq (k w N a b),diss_nonneg w N a b]
  · linarith

lemma corrected (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (hv : ∀ h, (∑ a, k w N a (h-a) * u a * u (h-a)) = v h) (h : G) :
    (∑ a ∈ clean p w N h, u a * u (h-a)) - v h =
      ∑ a, k w N a (h-a) * u a * u (h-a) * correction w N a (h-a) := by
  have hz : (∑ a ∈ clean p w N h, u a * u (h-a)) =
      ∑ a ∈ univ.filter (fun a => diss w N a (h-a) ≤ 1/128), u a * u (h-a) := by
    refine sum_subset (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_clean.mp ha).2⟩) ?_
    intro a ha hm
    by_contra hne
    have hh := mul_ne_zero_iff.mp hne
    exact hm (mem_clean.mpr ⟨⟨(amplitude_support hu _).mp hh.1,
      (amplitude_support hu _).mp hh.2⟩,(mem_filter.mp ha).2⟩)
  rw [hz, ← hv h,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hd : diss w N a (h-a) ≤ 1/128
  · rw [correction,ite_eq_left hd,ite_eq_left hd]
    simpa only [ite_eq_left (small hw hn hd)] using cutScale_eq (k w N a (h-a)) (u a) (u (h-a))
  · rw [correction,ite_eq_right hd,ite_eq_right hd]
    ring

theorem truncate (hf : SplitBound p w N B) (hB : 0 < B)
    (hw : ∀ x, 0 < w x) (hn : 1 ≤ N)
    (hu : ∀ a, u a ^ 2 = tilt p w N a)
    (hv : ∀ h, (∑ a, k w N a (h-a) * u a * u (h-a)) = v h) :
    (∑ h, ((∑ a ∈ clean p w N h, u a * u (h-a)) - v h)^2) ≤
      B * (128 * mean p w N) := by
  simp_rw [corrected hw hn hu hv]
  refine (hf.scaled hu (correction w N)).trans (mul_le_mul_of_nonneg_left ?_ hB.le)
  unfold mean
  rw [← E_mul_left]
  refine E_mono _ fun b _ => ?_
  rw [← E_mul_left]
  exact E_mono _ fun a _ => correction_bound hw hn a b

end LogRank.Dyadic.Rectangle
