module

public import LogRank.MarkedRows.Symmetry.Compare

/-! Simultaneous symmetry, bounded degrees and collisions of marked
positions. The number of positions grows exponentially in D. -/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Heat Entropy Entropy.Law Finset Real Stretched MonoidRows
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

namespace Retune
open MonoidRows.Symmetry

lemma symmetry_bound (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) :
    (draw η I).prob (fun u => ¬ symmetric η K u) ≤ exp (-L/5) := by
  let μ := draw η I
  let bad := fun u => ∃ z ∈ (univ : Finset (I × I)), fail η K z.1 z.2 u
  have hu : μ.prob bad ≤ (Fintype.card I:ℝ)^2 * exp (-L/3) := by
    have hh := prob_union_le μ (univ : Finset (I × I)) (fun z => fail η K z.1 z.2)
      (fun z _ => one_side h hs hb hdec z.1 z.2)
    rw [card_univ,Fintype.card_prod,Nat.cast_mul,← sq] at hh
    exact hh
  have hd : μ.prob (fun u => ¬ symmetric η K u) ≤ μ.prob bad + μ.prob bad := by
    nth_rw 2 [← prob_transpose η bad]
    refine le_trans ?_ (prob_or μ bad (fun u => bad (u.2,u.1)))
    refine μ.prob_mono fun u hbad => ?_
    by_contra! hno
    apply hbad
    intro i j
    constructor
    · exact fun hi => Classical.byContradiction fun hj => hno.2 ⟨(j,i),mem_univ _,hj,hi⟩
    · exact fun hj => Classical.byContradiction fun hi => hno.1 ⟨(i,j),mem_univ _,hi,hj⟩
  calc
    _ ≤ 2 * ((Fintype.card I:ℝ)^2 * exp (-L/3)) := by linarith only [hd,hu]
    _ ≤ 2 * (exp (L/80)^2 * exp (-L/3)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) h.nL 2) (exp_pos _).le)
        (by norm_num)
    _ ≤ _ := by
      rw [sq,← exp_add,← exp_add]
      exact absorb_exp (by linarith only [h.L1])

lemma degree_bound (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) :
    (draw η I).prob (fun u => ¬ bounded η K D u) ≤ exp (-L/5) := by
  let μ := draw η I
  let bad := fun (j : I) (u : (I → G) × (I → G)) => D < (J η K u.1 (u.2 j)).card
  have hu (j : I) (_ : j ∈ (univ : Finset I)) : μ.prob (bad j) ≤ exp (-L/3) := by
    exact few_J h hs hb j
  refine le_trans ?_ ((prob_union_le μ univ bad hu).trans ?_)
  · refine μ.prob_mono fun u hh => ?_
    obtain ⟨j,hj⟩ := not_forall.mp hh
    exact ⟨j,mem_univ _,lt_of_not_ge hj⟩
  rw [card_univ]
  refine le_trans (mul_le_mul_of_nonneg_right h.nL (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  linarith only [h.L1]

theorem simultaneous (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) :
    (draw η I).prob (fun u =>
      ¬ (symmetric η K u ∧ bounded η K D u ∧ bounded η K D (u.2,u.1))) ≤ exp (-L/6) := by
  let μ := draw η I
  let P := fun u : (I → G) × (I → G) => ¬ symmetric η K u
  let Q := fun u : (I → G) × (I → G) => ¬ bounded η K D u
  have hu : μ.prob P ≤ exp (-L/5) := symmetry_bound h hs hb hdec
  have hv : μ.prob Q ≤ exp (-L/5) := degree_bound h hs hb
  have hw : μ.prob (fun u => Q (u.2,u.1)) ≤ exp (-L/5) :=
    (prob_transpose η Q).trans_le hv
  have ht := (prob_or μ P _).trans (add_le_add hu
    ((prob_or μ Q (fun u => Q (u.2,u.1))).trans (add_le_add hv hw)))
  refine le_trans ?_ (ht.trans ?_)
  · exact μ.prob_mono fun _ hx => (not_and_or.mp hx).imp_right not_and_or.mp
  have hb' : 3 * exp (-L/5) ≤ exp (-L/6) := absorb_exp (by linarith only [h.L1])
  linarith only [hb']

theorem shared_bound (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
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

theorem scale_bound {n : ℕ} (h : MarkedRows.Scale d D n K L) :
    (D:ℝ)^2 / (n - 1 : ℝ) + exp (-L/6) ≤ exp (-90*(D:ℝ)) := by
  have hn : 2 ≤ (n:ℝ) := by exact_mod_cast h.n_two
  have hn' : 0 < (n-1:ℝ) := by linarith only [hn]
  have h₁ : 2 * exp (-L/6) ≤ exp (-90*(D:ℝ)) :=
    absorb_exp (by linarith only [h.hL,h.D1,h.D2])
  have h₂ : (D:ℝ)^2 / (n - 1 : ℝ) ≤ exp (-90*(D:ℝ))/2 := by
    rw [div_le_iff₀ hn']
    have he : exp (10*(D:ℝ)) ≤ (n:ℝ) * exp (-90*(D:ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h.hn₀ (exp_pos _).le)
      rw [← exp_add]
      exact le_of_eq (by ring_nf)
    have he' := mul_le_mul_of_nonneg_right hn (exp_pos (-90*(D:ℝ))).le
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 5*(D:ℝ))
      (le_trans (by linarith : 5*(D:ℝ) ≤ 5*(D:ℝ)+1) (add_one_le_exp _)) 2
    rw [sq (exp _),← exp_add] at hh
    rw [show 5*(D:ℝ) + 5*D = 10*D by ring] at hh
    linarith only [hh,sq_nonneg (D:ℝ),he,he']
  linarith only [h₁,h₂]

end Retune

theorem rare_collision (h : MarkedRows.Scale d D (Fintype.card I) K L) (hs : small η K d)
    (hb : MonoidHeat.WeakBound η K d) (hdec : Decoder η K) (j k : I) (hjk : j ≠ k) :
    (draw η I).prob (fun t => ¬ Disjoint (J η K t.1 (t.2 j)) (J η K t.1 (t.2 k)))
      ≤ exp (-90*(D:ℝ)) :=
  (Retune.shared_bound h hs hb hdec j k hjk).trans (Retune.scale_bound h)

end LogRank.MarkedRows
