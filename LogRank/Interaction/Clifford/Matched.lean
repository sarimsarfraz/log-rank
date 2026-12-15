module

public import LogRank.Interaction.Clifford.Spectrum

/-!
# Character matching and vanishing on every translated fiber

If the x-twist of U and the z-twist of V have no common H-type,
their character inner product over H vanishes. In fact the same
cancellation holds on every right translate of H. It is the
vanishing of a whole spectral projection of U ⊗ V*, not just a
vanishing of its trace.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G A ι κ N : Type} [Group G] [Fintype G] {H : Subgroup G}
  [Fintype A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [AddCommGroup N] [Fintype N]
  (P : Table H A) (π : H →* Multiplicative N) (U : URep G ι) (V : URep G κ)

def Matched (x z : AddChar N ℂ) : Prop :=
  ∃ u ∈ types P U, ∃ v ∈ types P V, twist P π x u = twist P π z v

def shiftedMult (x : AddChar N ℂ) (a : A) : ℂ :=
  P.multiplicity (U.restrict H) (twist P π (-x) a)

theorem combine_shiftedMult (x : AddChar N ℂ) (h : H) :
    P.combine (shiftedMult P π U x) h = U.chi (h:G) * x (π h).toAdd := by
  rw [← URep.restrict_chi, P.decompose,Table.combine,Table.combine,sum_mul]
  symm
  refine Fintype.sum_equiv (translations P π (Multiplicative.ofAdd x)) _ _ fun a => ?_
  rw [translations_apply,shiftedMult,twist_neg,chi_twist,mul_assoc]

theorem unmatched_orthogonal {x z : AddChar N ℂ} (hne : ¬ Matched P π U V x z) :
    ∑ h : H, (U.chi (h:G) * x (π h).toAdd) * conj (V.chi (h:G) * z (π h).toAdd) = 0 := by
  simp only [← combine_shiftedMult P π U,← combine_shiftedMult P π V]
  rw [P.combine_pair]
  suffices ∀ a, shiftedMult P π U x a * conj (shiftedMult P π V z a) = 0 by
    rw [sum_eq_zero (fun a _ => this a),mul_zero]
  intro a
  by_cases hu : twist P π (-x) a ∈ types P U
  · have hv : twist P π (-z) a ∉ types P V :=
      fun hv => hne ⟨_,hu,_,hv,by rw [twist_neg',twist_neg']⟩
    rw [mem_types,not_lt,Nat.le_zero] at hv
    rw [shiftedMult,shiftedMult,hv,Nat.cast_zero,map_zero,mul_zero]
  rw [mem_types,not_lt,Nat.le_zero] at hu
  rw [shiftedMult,hu,Nat.cast_zero,zero_mul]

theorem spectral_right (w : AddChar N ℂ) :
    spectral P π U w = (1 / (Fintype.card H:ℂ)) •
      ∑ h : H, conj (w (π h).toAdd) • U.mat (h:G) := by
  rw [spectral_eq]
  apply congrArg ((1 / (Fintype.card H:ℂ)) • ·)
  symm
  refine Fintype.sum_equiv (Equiv.inv H) _ _ fun h => ?_
  change _ = w (π h⁻¹).toAdd • U.mat ((h⁻¹:H):G)⁻¹
  rw [H.coe_inv,inv_inv,map_inv π,← AddChar.map_neg_eq_conj]
  rfl

theorem spectral_zero_of_orthogonal {w : AddChar N ℂ}
    (hw : ∑ h : H, U.chi (h:G) * conj (w (π h).toAdd) = 0) :
    spectral P π U w = 0 := by
  apply projection_zero
  rw [mem_types,not_lt,Nat.le_zero]
  have he := (U.restrict H).char_inner (P.rep (twist P π w P.triv))
  have hp : ∑ h : H, (U.restrict H).chi h * conj ((P.rep (twist P π w P.triv)).chi h) = 0 := by
    change ∑ h : H, (U.restrict H).chi h * conj (P.chi (twist P π w P.triv) h) = 0
    simp only [URep.restrict_chi,chi_twist,P.chi_triv,one_mul]
    exact hw
  rw [he,mul_eq_zero] at hp
  exact Nat.cast_eq_zero.mp (hp.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

include P in
theorem orthogonal_translate {w : AddChar N ℂ}
    (hw : ∑ h : H, U.chi (h:G) * conj (w (π h).toAdd) = 0) (g : G) :
    ∑ h : H, U.chi (g * (h:G)) * conj (w (π h).toAdd) = 0 := by
  have he := congrArg (fun M => (U.mat g * M).trace)
    (spectral_zero_of_orthogonal P π U hw)
  rw [spectral_right,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Matrix.mul_zero,
    Matrix.trace_zero,mul_eq_zero] at he
  have hh : (Fintype.card H:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hz := he.resolve_left (div_ne_zero one_ne_zero hh)
  rw [Matrix.mul_sum,Matrix.trace_sum] at hz
  refine Eq.trans (sum_congr rfl fun h _ => ?_) hz
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_comm,URep.chi,map_mul]

theorem unmatched_translate {x z : AddChar N ℂ} (hne : ¬ Matched P π U V x z) (g : G) :
    ∑ h : H, (U.chi (g * (h:G)) * x (π h).toAdd) *
      conj (V.chi (g * (h:G)) * z (π h).toAdd) = 0 := by
  let W := U.tensor (contragredient V)
  have hh (k : G) (n : N) :
      W.chi k * conj ((z-x) n) = U.chi k * x n * conj (V.chi k * z n) := by
    rw [show W.chi k = _ from URep.chi_tensor U (contragredient V) k,chi_contragredient,
      sub_eq_add_neg,AddChar.add_apply,AddChar.neg_apply,
      AddChar.map_neg_eq_conj,map_mul,map_mul,starRingEnd_self_apply]
    ring
  have hw : ∑ h : H, W.chi (h:G) * conj ((z-x) (π h).toAdd) = 0 := by
    simp only [hh]
    exact unmatched_orthogonal P π U V hne
  simpa only [hh] using orthogonal_translate P π W hw g


variable [H.Normal] {Q : Type} [Group Q] (ρ : Q →* AddMonoid.End N) (q : G →* Q)
  (he : ∀ g h, (π (conjH H g h)).toAdd = ρ (q g) (π h).toAdd)

omit [H.Normal] in
theorem matched_sub_iff (x z : AddChar N ℂ) : Matched P π U V x z ↔
    ∃ u ∈ types P U, ∃ v ∈ types P V, twist P π (z-x) v = u := by
  unfold Matched
  have hh (u v : A) : twist P π x u = twist P π z v ↔ twist P π (z-x) v = u := by
    rw [← (twist_injective P π (-x)).eq_iff,twist_neg,← twist_add,sub_eq_neg_add,eq_comm]
  simp only [hh]

omit [H.Normal] in
theorem matched_symm (x z : AddChar N ℂ) : Matched P π U V x z ↔ Matched P π V U z x := by
  constructor <;> rintro ⟨u,hu,v,hv,h⟩ <;> exact ⟨v,hv,u,hu,h.symm⟩

include he in
theorem matched_move (g : G) (x z : AddChar N ℂ) :
    Matched P π U V (dualAction ρ (q g) x) (dualAction ρ (q g) z) ↔ Matched P π U V x z := by
  have hm (k : G) (a b : AddChar N ℂ) (h : Matched P π U V a b) :
      Matched P π U V (dualAction ρ (q k) a) (dualAction ρ (q k) b) := by
    obtain ⟨u,hu,v,hv,h⟩ := h
    refine ⟨act P k u,(mem_types_act P U k _).mpr hu,act P k v,(mem_types_act P V k _).mpr hv,?_⟩
    rw [← act_twist_map P π ρ q he,← act_twist_map P π ρ q he,h]
  refine ⟨fun h => ?_,hm g _ _⟩
  simpa only [map_inv q, Interaction.act_inv] using hm g⁻¹ _ _ h

end LogRank.Interaction.Clifford
