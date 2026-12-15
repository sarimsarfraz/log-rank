module
public import LogRank.TangentArity.Bounds
public import LogRank.TangentArity.JetBound

/-! Counting the cuts and summing their weighted energies. -/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker

open PowersBlocks PowersBlocks.Second

abbrev Short (A : Type) (p : ℕ) := {s : Finset A // 1 ≤ s.card ∧ s.card ≤ 2*p}
abbrev Band (U : ℝ) := {l : Outcome U // l ≠ 0}

variable {A : Type} [Fintype A] [DecidableEq A] {p : ℕ} {S : ℝ}

lemma cuts_sum (h : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    ∑ s : Short A p, (1/S^2)^s.val.card ≤ 2 := by
  have hp : 0 < S := by linarith
  have hm : (Fintype.card A:ℝ)*(1/S^2) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc
    _ ≤ ∑ s : Finset A, (1/S^2)^s.card := by
      let v := fun s : Short A p => s.val
      have hh := sum_le_univ_sum_of_nonneg (s:=univ.image v)
        (f:=fun s : Finset A => (1/S^2)^s.card) (fun _ => by positivity)
      rwa [sum_image (Subtype.val_injective.injOn)] at hh
    _ ≤ 2 := by
      rw [← powerset_univ,Transport.sum_powers,card_univ]
      exact Transport.degree_sum (by positivity) hm

lemma weighted_cuts (h : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    ∑ s : Short A p, (S^(10*s.val.card))⁻¹ * S^(4*s.val.card) ≤ 2/S^4 := by
  have hp : 0 < S := by linarith
  rw [le_div_iff₀' (by positivity),mul_sum]
  refine le_trans ?_ (cuts_sum h hs (p:=p))
  refine sum_le_sum fun s _ => ?_
  rw [div_pow,one_pow,← pow_mul]
  have he : S^4*S^(4*s.val.card)*S^(2*s.val.card) ≤ S^(10*s.val.card) := by
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by linarith) (by have := s.property.1; omega)
  field_simp
  exact he

lemma short_count (h : (Fintype.card A:ℝ) ≤ S) (hs : 1000 ≤ S) :
    (Fintype.card (Short A p):ℝ) ≤ 2*S^(4*p) := by
  have hp : 0 < S := by linarith
  rw [← div_le_iff₀ (by positivity),← mul_one_div]
  refine le_trans ?_ (cuts_sum h hs (p:=p))
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun s _ => ?_
  rw [div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by linarith) (by have := s.property.2; omega))



variable {I : Type} [Fintype I] {m n R m₀ L Lr : ℕ} {k q C D Z : ℝ}

abbrev Tag (U : ℝ) (A : Type) (p : ℕ) := Band U × Short A p

namespace Budget
variable (g : Budget I m n p R m₀ S k q C D Z L Lr)
include g

lemma band : (Fintype.card (Band (bandWidth D S)):ℝ) ≤ S :=
  (Nat.cast_le.mpr (Fintype.card_le_of_injective _ Subtype.val_injective)).trans g.levels_le

lemma short_le (h : (Fintype.card A:ℝ) ≤ S) :
    (Fintype.card (Short A p):ℝ) ≤ q := by
  refine (short_count h g.base).trans (le_trans ?_ (g.power
    (j:=4*p+1) (by have := g.order; omega)))
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (by linarith only [g.base]) (pow_nonneg g.pos.le _)

lemma tags_le (h : (Fintype.card A:ℝ) ≤ S) :
    (Fintype.card (Tag (bandWidth D S) A p):ℝ) ≤ exp (q^100) := by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact (mul_le_mul (g.band.trans g.size) (g.short_le h) (by positivity) g.room.pos.le).trans
    ((sq q).symm.le.trans (g.room.short_power (by decide)))

lemma tags_cost (h : (Fintype.card A:ℝ) ≤ S)
    {H : Tag (bandWidth D S) A p → Mat I}
    (hh : ∀ t, (H t).trace ≤ Fintype.card I * S^(4*t.2.val.card)) :
    2*log (S^p)*(∑ t, (S^(10*t.2.val.card))⁻¹ * (H t).trace) ≤ Fintype.card I := by
  have hp := g.pos
  have hc := log_nonneg (one_le_pow₀ (n:=p) g.one)
  refine le_trans (b:=2*log (S^p)*((Fintype.card (Band (bandWidth D S)):ℝ) *
    (Fintype.card I * (2/S^4)))) ?_ ?_
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fintype.sum_prod_type,← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun l _ => ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (weighted_cuts (p:=p) h g.base)
      (Nat.cast_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    exact (mul_le_mul_of_nonneg_left (hh (l,s)) (by positivity : 0 ≤
      (S^(10*s.val.card))⁻¹)).trans_eq (mul_left_comm _ _ _)
  · refine le_trans (b:=2*S*(S*(Fintype.card I*(2/S^4)))) ?_ ?_
    · gcongr
      · linarith only [g.cost]
      exact g.band
    field_simp
    have hh : 4 ≤ S^2 := by nlinarith only [g.base]
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end Budget
end LogRank.TangentArity.Cut
