module
public import LogRank.SolvableSquare.Functional

/-!
# Pointwise replacement on regular pairs

The complement at each of the two labels contains the other label
and the same erased remainder. On disjoint parent sets the tests
multiply exactly. Off this event each of the two averaged expressions
has absolute value at most one.
-/
@[expose] public section
noncomputable section
namespace LogRank.SolvableSquare
open Entropy GroupEntropy CharacterMonoid CharacterMonoid.Key MonoidTest Finset
open scoped Classical ComplexConjugate Matrix InnerProductSpace

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}

open MonoidRows Entropy.Law
variable {I : Type} [Fintype I] [DecidableEq I]

variable {η : Law (Key P)} {K : ℝ} {D : ℕ} {u : Key P → G → ℂ} {dec : Key P → Key P → Key P}
    {X : I → Key P}
    (hu : ∀ a, Coeff (charVal a) (u a)) (hn : ∀ a, 0 < η a → size (u a) = 1)


variable {slot : (I → Key P) → Key P → Finset I}

def Regular (η : Law (Key P)) (K : ℝ) (D : ℕ)
    (slot : (I → Key P) → Key P → Finset I)
    (j k : I) (t : (I → Key P) × (I → Key P)) : Prop :=
  (J η K t.1 (t.2 j)).card ≤ D ∧ (J η K t.1 (t.2 k)).card ≤ D ∧
    Disjoint (J η K t.1 (t.2 j)) (J η K t.1 (t.2 k)) ∧
    slot t.1 (t.2 j+t.2 k) = J η K t.1 (t.2 j) ∪ J η K t.1 (t.2 k)

def Correct (η : Law (Key P)) (K : ℝ) (D : ℕ) (dec : Key P → Key P → Key P)
    (slot : (I → Key P) → Key P → Finset I)
    (j k : I) (t : (I → Key P) × (I → Key P)) : Prop :=
  Regular η K D slot j k t ∧
    Usable η K (fun x => x ≠ bad) dec j t ∧ Usable η K (fun x => x ≠ bad) dec k t

variable {j k : I} {t : (I → Key P) × (I → Key P)}

include hu in
theorem replace_eq (hjk : j ≠ k) (ht : 0 < draw η I t) (h : Correct η K D dec slot j k t) :
    score η K D u dec t.1 (t.2 j) (t.2 k) =
      functional η K D u dec t.1 slot (t.2 j+t.2 k) (remainder j k t.2)
        (u (t.2 j)*u (t.2 k)) := by
  obtain ⟨⟨hd,hc,hs,he⟩,hj,hk⟩ := h
  have ha := ready_of_usable hu ht hj hd
  have hb := ready_of_usable hu ht hk hc
  have hq := ((coupling η I).same t ht).trans (total_pair hjk t.2)
  have hw := hj.2.1.trans (rest_pair hjk t.2)
  have hw' := hk.2.1.trans ((rest_pair hjk.symm t.2).trans
    (congrArg (t.2 j + ·) (rem_swap k j t.2)))
  rw [functional,ite_eq_left (And.intro ha.total hq),avgLin_apply,score]
  refine E_congr _ fun g _ => ?_
  rw [avgLin_apply]
  refine E_congr _ fun ω _ => ?_
  have hf : Coeff (charVal (t.2 j)) (shift g (u (t.2 j))) := (hu _).shift g
  have hf' : Coeff (charVal (t.2 k)) (shift g (u (t.2 k))) := (hu _).shift g
  have hz := ha.support g
  have hz' := hb.support g
  rw [hw] at hz
  rw [hw'] at hz'
  have hp := test_key_product ha.total hs hq hf hf' hz hz' ω
  have hcode : Inventory.code (J η K t.1 (t.2 j),J η K t.1 (t.2 k)) =
      Inventory.incidence (slot t.1 (t.2 j+t.2 k)) := by
    rw [he]
    exact Inventory.code_disjoint hs
  rw [pairEval,hcode,token,token,ite_eq_left ha,ite_eq_left hb,hw,hw',hp,he]
  rfl

include hu hn in
theorem replacement (K : ℝ) (D : ℕ) (dec : Key P → Key P → Key P)
    (slot : (I → Key P) → Key P → Finset I) (hjk : j ≠ k) :
    (draw η I).E (fun t => score η K D u dec t.1 (t.2 j) (t.2 k)) ≤
      (∑ s, size (bundle η u s)) +
        2*(draw η I).prob (fun t => ¬ Correct η K D dec slot j k t) := by
  refine le_trans ?_ (add_le_add_left (functional_mean K D dec hu slot hjk) _)
  rw [Law.prob_E,← E_mul_left,← Law.E_add]
  refine E_mono _ fun t ht => ?_
  split
  · have hp := (draw η I).le_push Prod.snd t
    rw [(coupling η I).right] at hp
    have hv := Law.tensor_pos (fun _ : I => η) (ht.trans_le hp)
    have hl := (abs_le.mp (score_bound hu hn K D dec t.1 (t.2 j) (t.2 k))).2
    have hr := (abs_le.mp (functional_unit K D dec t.1 hu hn slot (hv j) (hv k)
      (remainder j k t.2))).1
    linarith only [hl,hr]
  rename_i h
  rw [mul_zero,add_zero,replace_eq hu hjk ht (not_not.mp h)]

end LogRank.SolvableSquare
