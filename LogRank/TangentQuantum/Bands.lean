module
public import LogRank.TangentQuantum.Mesh

/-! Matched bands in physical space, selected without a lower spectral cutoff. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable [DecidableEq V] [DecidableEq S]

structure Bands (t : Signal μ V) (s : Signal μ S) (d M : ℝ) where
  I : Type
  [fin : Fintype I]
  left : I → Finset V
  right : I → Finset S
  low : I → ℝ
  pos : ∀ r, 0 < low r
  apartL : Pairwise (fun r q => Disjoint (left r) (left q))
  apartR : Pairwise (fun r q => Disjoint (right r) (right q))
  active : ∀ r, ∀ i ∈ left r, 0 < mass t i
  lower : ∀ r, ∀ j ∈ right r, low r ≤ mass s j
  upper : ∀ r, ∀ i ∈ left r, d * mass t i ≤ M * low r

attribute [instance] Bands.fin

variable {t : Signal μ V} {s : Signal μ S} {u : Signal μ U}
  {J : Matrix (U × S) V ℝ} {d M m : ℝ}

def Bands.test (B : Bands t s d M) (u : Signal μ U) : ℝ :=
  ∑ r, ∑ i ∈ B.left r, ∑ j ∈ B.right r, coupling t s u i j

lemma Bands.test_nn (B : Bands t s d M) (u : Signal μ U) : 0 ≤ B.test u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => coupling_nn _ _ _ _ _

lemma bands_sum {I Y : Type} [Fintype I] [Fintype Y] (f : I → Finset Y)
    (hf : Pairwise (fun r q => Disjoint (f r) (f q)))
    {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ r, ∑ i ∈ f r, g i ≤ ∑ i, g i := by
  rw [← sum_biUnion (by exact fun i _ j _ hij => hf hij)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hg i

lemma Bands.test_le (B : Bands t s d M) (h : Lift t s u J) : B.test u ≤ 1 := by
  refine le_trans ?_ h.total.le
  refine le_trans ?_ (bands_sum B.left B.apartL fun _ =>
    sum_nonneg fun _ _ => coupling_nn _ _ _ _ _)
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => coupling_nn _ _ _ _ _)

lemma Bands.captures (B : Bands t s d M) (h : Lift t s u J)
    {P : V × S → Prop} (hP : ∀ i j, 0 < coupling t s u i j → P (i,j) →
      ∃ r, i ∈ B.left r ∧ j ∈ B.right r) :
    h.joint.prob P ≤ B.test u := by
  have he (r : B.I) :
      ∑ i ∈ B.left r, ∑ j ∈ B.right r, coupling t s u i j =
      ∑ i, ∑ j, if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0 := by
    rw [← sum_filter_of_ne (s := univ) (p := fun i => i ∈ B.left r) (by
      intro i hi h
      by_contra ho
      exact h (by simp [ho]))]
    simp only [filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun i hi => ?_
    simp [hi]
  simp only [Bands.test,he,Law.prob,Fintype.sum_prod_type,Lift.joint]
  rw [sum_comm (s := univ) (t := univ) (f := fun r i =>
    ∑ j, if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0)]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun r j =>
    if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0)]
  refine sum_le_sum fun j _ => ?_
  have hp (r : B.I) : 0 ≤ if i ∈ B.left r ∧ j ∈ B.right r then coupling t s u i j else 0 :=
    by split <;> first | exact coupling_nn _ _ _ _ _ | exact le_rfl
  split
  next hg =>
    rcases (coupling_nn t s u i j).eq_or_lt with hz|hz
    · exact hz.symm.le.trans (sum_nonneg fun _ _ => hp _)
    obtain ⟨r,hr⟩ := hP i j hz hg
    refine le_trans ?_ (single_le_sum (fun k _ => hp k) (mem_univ r))
    simp [hr.1,hr.2]
  · exact sum_nonneg fun _ _ => hp _

lemma Lift.select (h : Lift t s u J) (hu : 0 < Fintype.card U) {b : ℝ} (hb : 1 ≤ b)
    (hj : Op J (b^2)) (hm : 1000 ≤ log m) (hbm : b^1000 ≤ m)
    (hg : h.joint.E (score t s U) ≤ 1.34 * log m) :
    ∃ B : Bands t s (Fintype.card U) (m^(1.55:ℝ)), 0.0001 ≤ B.test u := by
  let d : ℝ := Fintype.card U
  let L := log m
  have hd : 0 < d := Nat.cast_pos.mpr hu
  have hm0 : 0 < m := by
    have h0 : 0 < b := by linarith
    exact (by positivity : 0 < b^1000).trans_le hbm
  have hl : 0 < L := by unfold L; linarith
  have hgood := central hl hg (score_tail hm hb hbm (h.small hj hu))
  let a i := log d + log (mass t i)
  let f j := log (mass s j)
  obtain ⟨k,hk⟩ := offset_exists hl h.joint (fun z => a z.1) (fun z => f z.2) hgood
  let T := univ.image fun j => mesh L (f j)
  let F (r : T) := univ.filter fun i => 0 < mass t i ∧ mesh L (a i + L) = r.val + (k:ℤ)
  let G (r : T) := univ.filter fun j => 0 < mass s j ∧ mesh L (f j) = r.val
  let w (r : T) := exp ((r.val:ℝ)*(L/50))
  have hF : Pairwise (fun r q => Disjoint (F r) (F q)) := by
    intro r q hr
    apply disjoint_left.mpr
    intro i hi hi'
    exact hr (Subtype.ext (add_right_cancel (((mem_filter.mp hi).2.2).symm.trans
      (mem_filter.mp hi').2.2)))
  have hG : Pairwise (fun r q => Disjoint (G r) (G q)) := by
    intro r q hr
    apply disjoint_left.mpr
    intro j hj hj'
    exact hr (Subtype.ext (((mem_filter.mp hj).2.2).symm.trans (mem_filter.mp hj').2.2))
  have hw (r : T) (j : S) (hj : j ∈ G r) : w r ≤ mass s j := by
    obtain ⟨hp,hc⟩ := (mem_filter.mp hj).2
    unfold w
    rw [← hc, ← Real.le_log_iff_exp_le hp]
    exact mesh_low hl (f j)
  have ht (r : T) (i : V) (hi : i ∈ F r) :
      d * mass t i ≤ m^(1.55:ℝ) * w r := by
    obtain ⟨hp,hc⟩ := (mem_filter.mp hi).2
    have he := mesh_upper hl hc
    apply (Real.log_le_log_iff (by positivity) (by unfold w; positivity)).mp
    unfold w
    rw [Real.log_mul hd.ne' hp.ne',Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hm0, Real.log_exp]
    exact he
  let B : Bands t s d (m^(1.55:ℝ)) :=
    ⟨T,F,G,w,fun _ => exp_pos _,hF,hG,fun _ _ hi => (mem_filter.mp hi).2.1,hw,ht⟩
  refine ⟨B,hk.trans (B.captures h ?_)⟩
  intro i j hp he
  have ht' := h.active (i,j) hp
  let r : T := ⟨mesh L (f j),mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  exact ⟨r,mem_filter.mpr ⟨mem_univ _,ht'.1,he⟩,mem_filter.mpr ⟨mem_univ _,ht'.2,rfl⟩⟩

end LogRank.TangentQuantum
