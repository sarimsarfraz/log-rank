module

public import LogRank.MonoidRows.Symmetry.One

/-!
# Simultaneous symmetry and bounded degrees

First prove a directional comparison. Transposing the rows costs no
probability, which gives both directions after one union bound. The
hidden-position estimate controls the degrees in either orientation.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Symmetry
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  {η : Law G} {K L : ℝ} {d D : ℕ}

def symmetric (η : Law G) (K : ℝ) (u : (I → G) × (I → G)) : Prop :=
  ∀ i j, i ∈ J η K u.1 (u.2 j) ↔ j ∈ J η K u.2 (u.1 i)

def bounded (η : Law G) (K : ℝ) (D : ℕ) (u : (I → G) × (I → G)) : Prop :=
  ∀ j, (J η K u.1 (u.2 j)).card ≤ D

lemma symmetry_bound (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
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

lemma degree_bound (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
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

theorem simultaneous (h : Scale d D (Fintype.card I) K L) (hs : small η K d)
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

end LogRank.MonoidRows.Symmetry

