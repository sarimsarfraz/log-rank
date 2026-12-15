module
public import LogRank.Marton.Descent
public import LogRank.Marton.Minimum
public import LogRank.Marton.Stabilizer

/-! Entropic Marton projection for a finite group of exponent two. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem condH_sum (p x : Law G) : condH (p.pair x) Prod.fst row = x.H := by
  have hi : Function.Injective (fun t : G × G => (t.1,row t)) := by
    intro a b h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    unfold row at h₂
    rw [h₁] at h₂
    exact Prod.ext h₁ (add_left_cancel h₂)
  have h := chain (p.pair x) Prod.fst row
  rw [H_inj _ hi,H_pair,pair_fst] at h
  linarith

/-- If the added law is supported in a single coset, the sum
retains the quotient observation and at least the added entropy. -/
theorem quotient_bound (p x : Law G) (V : AddSubgroup G)
    (h : ∀ i j, 0 < x i → 0 < x j → i-j ∈ V) :
    (p.push (QuotientAddGroup.mk' V)).H + x.H ≤ (p ⊛ x).H := by
  let f := QuotientAddGroup.mk' V
  let F := fun t : G × G => f t.1
  have h₁ : ((p.pair x).push (fun t => (F t,row t))).H ≤
      ((p.pair x).push row).H := by
    refine H_mono _ fun t s ht hs he => Prod.ext ?_ he
    have hk : f t.2 = f s.2 :=
      QuotientAddGroup.eq_iff_sub_mem.mpr (h _ _ (pair_pos p x ht).2 (pair_pos p x hs).2)
    have he' := congrArg f he
    rw [row,row,map_add,map_add,hk] at he'
    exact add_right_cancel he'
  have h₂ : condH (p.pair x) Prod.fst row ≤ condH (p.pair x) F row :=
    condH_mono _ (fun _ _ _ _ he => congrArg f he) _
  rw [chain,show (p.pair x).push F = _ from push_fst p x f,
    show (p.pair x).push row = _ from pair_sum p x] at h₁
  rw [condH_sum] at h₂
  exact (add_le_add le_rfl h₂).trans h₁

theorem Optimal.project (p x y : Law G) (ho : Optimal p x y) (hb : ∀ i : G, i+i = 0) :
    (p.push (QuotientAddGroup.mk' (periods y))).H ≤ score p x y ∧
      log (Nat.card (periods y) : ℝ) ≤ p.H + score p x y := by
  have hd := ho.zero hb
  have hx := y.H_conv_ge x
  rw [conv_comm] at hx
  have hy := x.H_conv_ge y
  have hp := y.H_conv_ge p
  rw [conv_comm] at hp
  unfold d at hd
  have he : (x ⊛ y).H ≤ y.H := by linarith
  have hq := quotient_bound p x (periods y) (fun _ _ hi hj => support_periods he hi hj)
  unfold score d
  constructor
  · linarith
  · linarith [log_card_periods y,p.H_conv_ge x,p.H_conv_ge y]

/-- Project away a subgroup of controlled size while leaving entropy
bounded by twelve times the entropy growth under self-convolution. -/
theorem project (hb : ∀ i : G, i+i = 0) (p : Law G) :
    ∃ V : AddSubgroup G, (p.push (QuotientAddGroup.mk' V)).H ≤
      12 * ((p ⊛ p).H - p.H) ∧ log (Nat.card V : ℝ) ≤ 13 * p.H := by
  obtain ⟨x,y,ho⟩ := exists_optimal p
  obtain ⟨h₁,h₂⟩ := ho.project p x y hb
  have h₃ := ho p p
  have he : score p p p = 12 * ((p ⊛ p).H - p.H) := by
    unfold score d
    ring
  rw [he] at h₃
  exact ⟨periods y,h₁.trans h₃,by linarith [p.H_conv_le p]⟩

end LogRank.Marton
