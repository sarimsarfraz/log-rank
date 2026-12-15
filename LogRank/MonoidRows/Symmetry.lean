module

public import LogRank.MonoidRows.Symmetry.Bound

/-!
# Collisions of strong parent sets

The relation of strong positions has degree at most D on both sides
outside one exceptional event. At most D² outputs can share a parent
with any specified output. Output exchangeability converts this count
into a probability bound for two distinct indices.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

namespace Symmetry

def shared (η : Law G) (K : ℝ) (j k : I) (u : (I → G) × (I → G)) : Prop :=
  ¬ Disjoint (J η K u.1 (u.2 j)) (J η K u.1 (u.2 k))

lemma shared_prob (η : Law G) (K : ℝ) {j k r : I} (hjk : j ≠ k) (hjr : j ≠ r) :
    (draw η I).prob (shared η K j r) = (draw η I).prob (shared η K j k) := by
  have h : (fun u : (I → G) × (I → G) => shared η K j k (u.1,u.2 ∘ Equiv.swap k r)) =
      shared η K j r := by
    funext u
    simp only [shared,Function.comp_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hjk hjr]
  rw [← h,prob_E,prob_E]
  exact MonoidRows.E_perm η (Equiv.swap k r) (fun u => if shared η K j k u then 1 else 0)

lemma shared_card (j : I) (u : (I → G) × (I → G))
    (hs : symmetric η K u) (h₁ : bounded η K D u) (h₂ : bounded η K D (u.2,u.1)) :
    ((univ.erase j).filter fun k => shared η K j k u).card ≤ D^2 := by
  let A := J η K u.1 (u.2 j)
  let B := fun i => J η K u.2 (u.1 i)
  have hsub : ((univ.erase j).filter fun k => shared η K j k u) ⊆ A.biUnion B := by
    intro k hk
    obtain ⟨i,hi,hik⟩ := not_disjoint_iff.mp (mem_filter.mp hk).2
    exact mem_biUnion.mpr ⟨i,hi,(hs i k).mp hik⟩
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _i ∈ A, D := sum_le_sum fun i _ => h₂ i
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,sq]
      exact Nat.mul_le_mul_right D (h₁ j)

lemma average (η : Law G) (K : ℝ) (j k : I) (hjk : j ≠ k) :
    (Fintype.card I - 1 : ℝ) * (draw η I).prob (shared η K j k) =
      (draw η I).E fun u => (((univ.erase j).filter fun r => shared η K j r u).card : ℝ) := by
  let μ := draw η I
  have hcard : ((univ.erase j).card : ℝ) = (Fintype.card I - 1 : ℝ) := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨j⟩),
      Nat.cast_one]
  calc
    _ = ∑ _r ∈ univ.erase j, μ.prob (shared η K j k) := by
      rw [sum_const,nsmul_eq_mul,hcard]
    _ = ∑ r ∈ univ.erase j, μ.prob (shared η K j r) :=
      sum_congr rfl fun r hr => (shared_prob η K hjk (mem_erase.mp hr).1.symm).symm
    _ = _ := by
      simp only [prob_E]
      rw [← E_sum_finset]
      exact μ.E_congr fun u _ => sum_boole (fun r => shared η K j r u) (univ.erase j)

/-- The explicit exchangeability estimate, before substituting n and L. -/
theorem shared_bound (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) (j k : I) (hjk : j ≠ k) :
    (draw η I).prob (shared η K j k) ≤
      (D:ℝ)^2 / (Fintype.card I - 1 : ℝ) + exp (-L/6) := by
  let μ := draw η I
  let n := (Fintype.card I - 1 : ℝ)
  let bad := fun u : (I → G) × (I → G) =>
    ¬ (symmetric η K u ∧ bounded η K D u ∧ bounded η K D (u.2,u.1))
  have hn : 0 < n := sub_pos.mpr (by exact_mod_cast h.n_two)
  have hbad : μ.prob bad ≤ exp (-L/6) := simultaneous h hs hb hdec
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add,mul_div_cancel₀ _ hn.ne']
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad hn.le))
  rw [average η K j k hjk,prob_E,← E_mul_left,← μ.E_const ((D:ℝ)^2),← E_add]
  refine μ.E_mono fun u _ => ?_
  by_cases hu : bad u
  · rw [ite_eq_left hu,mul_one]
    have hcard := card_filter_le (univ.erase j) (fun r => shared η K j r u)
    have hle : (((univ.erase j).filter fun r => shared η K j r u).card : ℝ) ≤ n := by
      dsimp [n]
      rw [card_erase_of_mem (mem_univ _),card_univ] at hcard
      rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨j⟩)]
      exact Nat.cast_le.mpr hcard
    exact hle.trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [ite_eq_right hu,mul_zero,add_zero]
  obtain ⟨he,h₁,h₂⟩ := not_not.mp hu
  exact_mod_cast shared_card j u he h₁ h₂

theorem scale_bound {n : ℕ} (h : Scale d D n K L) :
    (D:ℝ)^2 / (n - 1 : ℝ) + exp (-L/6) ≤ exp (-50*(D:ℝ)^2) := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast h.n_two
  have hn' : 0 < (n-1:ℝ) := by linarith only [hn]
  have h₁ : 2 * exp (-L/6) ≤ exp (-50*(D:ℝ)^2) :=
    absorb_exp (by linarith only [h.hL,h.D1,h.D2,h.D3])
  have h₂ : (D:ℝ)^2 / (n - 1 : ℝ) ≤ exp (-50*(D:ℝ)^2)/2 := by
    rw [div_le_iff₀ hn']
    have he : exp (50*(D:ℝ)^2) ≤ (n:ℝ) * exp (-50*(D:ℝ)^2) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.hn₀ (exp_pos _).le)
      rw [← exp_add]
      exact le_of_eq (by ring_nf)
    have he' := mul_le_mul_of_nonneg_right hn (exp_pos (-50*(D:ℝ)^2)).le
    linarith only [add_one_le_exp (50*(D:ℝ)^2),sq_nonneg (D:ℝ),he,he']
  linarith only [h₁,h₂]

end Symmetry

/-- The two output positions are arbitrary and distinct. -/
theorem rare_collision (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.ShortBound η K d) (hdec : Decoder η K) (j k : I) (hjk : j ≠ k) :
    (draw η I).prob (fun t => ¬ Disjoint (J η K t.1 (t.2 j)) (J η K t.1 (t.2 k)))
      ≤ exp (-50*(D:ℝ)^2) :=
  (Symmetry.shared_bound h hs (short_to_weak hb) hdec j k hjk).trans (Symmetry.scale_bound h)

end LogRank.MonoidRows

