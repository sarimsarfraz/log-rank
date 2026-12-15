module
public import LogRank.Park.Size
public import LogRank.Entropy.Forecast

/-! The entropy lost in a quotient increases under convolution. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

variable (V : AddSubgroup G) (p q : Law G)

/-- A uniform shift within the subgroup. -/
def fog : Law G where
  mass x := if x ∈ V then 1/(Nat.card V : ℝ) else 0
  nn x := by split <;> positivity
  total := by
    rw [← Finset.sum_filter]
    have hh : ∀ x : G, x ∈ univ.filter (· ∈ V) ↔ x ∈ V := by simp
    rw [Finset.sum_subtype (F := (inferInstance : Fintype V)) _ hh]
    simp [Nat.card_eq_fintype_card,Fintype.card_ne_zero]

lemma fog_support {x : G} (h : 0 < fog V x) : x ∈ V := by
  by_contra hn
  simp [fog,hn] at h

lemma smooth_apply (x : G) :
    (p ⊛ fog V) x = proj V p (QuotientAddGroup.mk' V x) / (Nat.card V:ℝ) := by
  rw [conv_apply,proj,push_apply,E,E,sum_div]
  refine sum_congr rfl fun y _ => ?_
  have h : QuotientAddGroup.mk' V y = QuotientAddGroup.mk' V x ↔ x-y ∈ V := by
    rw [eq_comm]
    exact QuotientAddGroup.eq_iff_sub_mem
  simp only [fog,h]
  split <;> simp [div_eq_mul_inv]

lemma smooth_H :
    (p ⊛ fog V).H = (proj V p).H + size V := by
  let qmap := QuotientAddGroup.mk' V
  have he : (p ⊛ fog V).E (fun z => log ((p ⊛ fog V) z)) =
      p.E (fun x => log (proj V p (qmap x)) - size V) := by
    rw [E_conv]
    refine p.E_congr fun x hx => ?_
    rw [← (fog V).E_const (log _ - _)]
    refine (fog V).E_congr fun y hy => ?_
    have hv : qmap y = 0 := by
      rw [← AddMonoidHom.mem_ker,QuotientAddGroup.ker_mk']
      exact fog_support V hy
    have hp : 0 < proj V p (qmap x) :=
      (p.push_pos_iff qmap _).mpr ⟨x,hx,rfl⟩
    have hc : 0 < Nat.card V := Nat.card_pos
    rw [smooth_apply,map_add,hv,add_zero,log_div hp.ne' (by positivity)]
    rfl
  rw [E_log,E_sub,E_const,← E_push p qmap (fun z => log (proj V p z))] at he
  change -(p ⊛ fog V).H = (proj V p).E (fun z => log (proj V p z)) - size V at he
  rw [E_log] at he
  linarith

def hidden (p : Law G) (V : AddSubgroup G) := p.H - (proj V p).H

lemma hidden_nn : 0 ≤ hidden p V := sub_nonneg.mpr (proj_H_le p V)

lemma hidden_conv : hidden p V ≤ hidden (p ⊛ q) V := by
  have h := H_conv_increment q p (fog V)
  rw [← conv_assoc,conv_comm q p,smooth_H,smooth_H] at h
  unfold hidden
  linarith

lemma inter_proj :
    inter p q ≤ hidden q V + inter (proj V p) (proj V q) := by
  have h := hidden_conv V p q
  unfold hidden at *
  rw [proj_conv] at h
  unfold inter
  linarith

lemma inter_cost : inter p q ≤ hidden q V + (proj V p).H :=
  (inter_proj V p q).trans (add_le_add le_rfl (inter_le _ _))

end LogRank.Park
