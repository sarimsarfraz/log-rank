module
public import LogRank.Fractional.Margin.Terminal

/-!
# Separation of the majority profile

A set on which each row has at most a τ minority yields a profile on
the rows. The mean column vector separates the two classes with a
margin whenever τ is at most one quarter of the original gap.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Margin
open Finset Real
open scoped Classical RealInnerProductSpace

variable {X Y : Type}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Profile (P : X → Y → Prop) (S : Finset Y) (τ : ℝ) (D : Finset X) : Prop where
  nonempty : S.Nonempty
  yes : ∀ x ∈ D, ((S.filter fun y => ¬P x y).card:ℝ) ≤ τ * S.card
  no : ∀ x ∉ D, ((S.filter fun y => P x y).card:ℝ) ≤ τ * S.card

variable {P : X → Y → Prop} {u : X → V} {v : Y → V} {N δ τ : ℝ}
variable {S : Finset Y} {D : Finset X}

lemma Stable.profile [Fintype X] (hs : Stable P S τ) (hn : S.Nonempty) :
    ∃ D, Profile P S τ D := by
  let D := univ.filter fun x => ((S.filter fun y => ¬P x y).card:ℝ) ≤ τ * S.card
  refine ⟨D,hn,fun _ hx => (mem_filter.mp hx).2,fun x hx => ?_⟩
  exact (hs x).resolve_left fun he => hx (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma Gap.upper (h : Gap P u v N δ) (x : X) (y : Y) : ⟪u x,v y⟫ ≤ N := by
  have hn := sq_nonneg ‖u x - v y‖
  rw [norm_sub_sq_real] at hn
  linarith only [hn,h.left x,h.right y]

lemma Gap.total (h : Gap P u v N δ) (x : X) (S : Finset Y) :
    ∑ y ∈ S, ⟪u x,v y⟫ = ∑ y ∈ S.filter (fun y => P x y), ⟪u x,v y⟫ := by
  symm
  exact sum_subset (filter_subset _ _) fun y hy hn =>
    h.miss x y (fun hp => hn (mem_filter.mpr ⟨hy,hp⟩))

lemma Profile.high (hp : Profile P S τ D) (h : Gap P u v N δ) (ht : τ ≤ δ/4)
    {x : X} (hx : x ∈ D) :
    3*δ/4*N ≤ ⟪u x,avg (fun y : S => v y.val)⟫ := by
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp.nonempty)
  have hd := hp.yes x hx
  have hc := card_filter_add_card_filter_not (s := S) (fun y => P x y)
  have hc' : ((S.filter fun y => P x y).card:ℝ) + ((S.filter fun y => ¬P x y).card:ℝ) =
      S.card := by exact_mod_cast hc
  have hcard : 3/4 * (S.card:ℝ) ≤ (S.filter fun y => P x y).card := by
    have ht' : τ ≤ 1/4 := by linarith only [ht,h.one]
    linarith only [hc',hd,mul_le_mul_of_nonneg_right ht' hs.le]
  rw [inner_avg,avg_real,Fintype.card_coe,le_div_iff₀ hs,
    sum_coe_sort S (fun y => ⟪u x,v y⟫),h.total]
  have hn := h.pos
  have hδ := h.dpos
  calc
    _ = (3/4 * S.card) * (δ*N) := by ring
    _ ≤ ((S.filter fun y => P x y).card:ℝ) * (δ*N) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _ ∈ S.filter (fun y => P x y), δ*N := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun y hy => h.hit x y (mem_filter.mp hy).2

lemma Profile.low (hp : Profile P S τ D) (h : Gap P u v N δ) (ht : τ ≤ δ/4)
    {x : X} (hx : x ∉ D) :
    ⟪u x,avg (fun y : S => v y.val)⟫ ≤ δ/4*N := by
  have hs : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hp.nonempty)
  have hc := (hp.no x hx).trans (mul_le_mul_of_nonneg_right ht hs.le)
  rw [inner_avg,avg_real,Fintype.card_coe,div_le_iff₀ hs,
    sum_coe_sort S (fun y => ⟪u x,v y⟫),h.total]
  refine (sum_le_sum (fun y _ => h.upper x y)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc h.pos.le).trans_eq (by ring)

end LogRank.Fractional.Margin
