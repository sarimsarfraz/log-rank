module
public import LogRank.Brouwer.Grid

/-! A dominant cell on a fine net is small, with small missing coordinates. -/
@[expose] public section
noncomputable section
namespace LogRank.Brouwer
open Finset
open scoped Classical


theorem net {E : Type} [MetricSpace E] [CompactSpace E] [Nonempty E]
    {δ : ℝ} (hd : 0 < δ) :
    ∃ T : Finset E, T.Nonempty ∧ ∀ x : E, ∃ y : ↥T, dist x y.val < δ := by
  obtain ⟨s,_,hs,h⟩ := (isCompact_univ (X := E)).finite_cover_balls hd
  have h' (x : E) : ∃ y : ↥hs.toFinset, dist x y.val < δ := by
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (h (Set.mem_univ x))
    obtain ⟨hy,he⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y,hs.mem_toFinset.mpr hy⟩,he⟩
  obtain ⟨y,_⟩ := h' (Classical.arbitrary E)
  exact ⟨_,⟨y.val,y.property⟩,h'⟩

variable {I T : Type} [Fintype I] [Nonempty I] [Fintype T] [Nonempty T]

lemma small_cell {δ : ℝ} (hd : 0 < δ) (p : T → simplex I) (c : T → I)
    (hn : ∀ x : simplex I, ∃ t, dist x (p t) < δ) :
    ∃ S : Finset T, S.Nonempty ∧ ∃ m : I → ℝ,
      (∀ i, 0 ≤ m i) ∧ (∀ i, 0 < m i → ∃ a ∈ S, c a = i) ∧
      ∀ a ∈ S, ∀ i, m i ≤ (p a).val i ∧
        (p a).val i ≤ m i + Fintype.card I * δ := by
  obtain ⟨S,hS,h⟩ := grid_cell p c
  let m (i : I) := if i ∈ S.image c then S.inf' hS fun t => (p t).val i else 0
  have hm (i : I) : 0 ≤ m i := by
    unfold m
    split
    · exact le_inf' _ _ fun t _ => (p t).property.1 i
    exact le_rfl
  have low (a : T) (ha : a ∈ S) (i : I) : m i ≤ (p a).val i := by
    unfold m
    split
    · exact inf'_le _ ha
    exact (p a).property.1 i
  have hI : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hs : 1 - ∑ i, m i ≤ Fintype.card I * δ := by
    by_contra! he
    let t := (1 - ∑ i, m i) / Fintype.card I
    have ht : δ < t := (lt_div_iff₀ hI).mpr (by rwa [mul_comm])
    have hp : (fun i => m i+t) ∈ simplex I := by
      refine ⟨fun i => add_nonneg (hm i) (hd.trans ht).le,?_⟩
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
      unfold t
      rw [mul_div_cancel₀ _ hI.ne']
      ring
    let x : simplex I := ⟨_,hp⟩
    obtain ⟨z,hz⟩ := hn x
    obtain ⟨a,ha,hu⟩ := h z
    have hh : (p z).val (c a) ≤ m (c a) := by
      unfold m
      rw [ite_eq_left (mem_image_of_mem c ha)]
      exact le_inf' _ _ hu
    have hh' := (dist_le_pi_dist x.val (p z).val (c a)).trans_lt hz
    rw [Real.dist_eq,abs_lt] at hh'
    have hh'' : m (c a) + t - (p z).val (c a) < δ := hh'.2
    linarith
  refine ⟨S,hS,m,hm,?_,fun a ha i => ⟨low a ha i,?_⟩⟩
  · intro i hi
    by_contra he
    have hm' : i ∉ S.image c := fun h => he (mem_image.mp h)
    simp only [m,ite_eq_right hm',lt_self_iff_false] at hi
  have hu := single_le_sum (s := univ) (f := fun j => (p a).val j - m j)
    (fun j _ => sub_nonneg.mpr (low a ha j)) (mem_univ i)
  rw [sum_sub_distrib,(p a).property.2] at hu
  linarith

end LogRank.Brouwer
