module
public import LogRank.MarkedRows.Conditional

/-!
# Conditioning on a few records gives a nearly independent pair

Even before using exchangeability, a fixed target cannot have
substantial conditional dependence with every unrevealed position at
each step. The choice of positions and conditioning set is deterministic.
-/
@[expose] public section
noncomputable section
namespace LogRank.MarkedRows
open Entropy Entropy.Law Heat MonoidRows Finset Real
open Stretched (absorb_exp absorb_exp_lt)
open scoped Classical

variable {Ω I B : Type} [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype B]
  {ν : Law Ω} {R : Ω → I → B} {d D n : ℕ} {K L : ℝ}

omit [Fintype Ω] [Fintype I] [Fintype B] in
lemma view_insert (R : Ω → I → B) (s : Finset I) (j : I) (x y : Ω) :
    (view R s x,R x j) = (view R s y,R y j) ↔ view R (insert j s) x = view R (insert j s) y := by
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨he,hj⟩
    funext i
    rcases mem_insert.mp i.property with hi|hi
    · change R x i = R y i
      rwa [hi]
    exact congrFun he ⟨i,hi⟩
  exact fun he => ⟨funext fun i => congrFun he ⟨i,mem_insert_of_mem i.property⟩,
    congrFun he ⟨j,mem_insert_self _ _⟩⟩

omit [Fintype I] [DecidableEq I] in
lemma empty_condH (ν : Law Ω) (R : Ω → I → B) (j : I) :
    condH ν (view R ∅) (fun y => R y j) = (ν.push (fun y => R y j)).H := by
  have he (x y : Ω) : view R ∅ x = view R ∅ y := by
    funext i
    exact (notMem_empty _ i.property).elim
  have hν (x) (hx : 0 < ν x) : posterior ν (view R ∅) x = ν := by
    apply Law.ext
    intro y
    rw [posterior_apply ν _ hx y,prob]
    simp only [ite_eq_left (he _ _),ν.total,div_one]
  rw [condH_eq,← ν.E_const (ν.push (fun y => R y j)).H]
  exact ν.E_congr fun x hx => by rw [hν x hx]

theorem select_pair {m : ℕ} {M ε : ℝ}
    (hm : m < Fintype.card I) (hh : ∀ i, (ν.push (fun y => R y i)).H ≤ M)
    (hp : 0 ≤ ε) (he : 4*M < (m:ℝ) * ε^2) :
    ∃ (s : Finset I) (j k : I), s.card < m ∧ j ∉ s ∧ k ∉ s ∧ j ≠ k ∧
      ν.E (fun x => dependence (posterior ν (view R s) x)
        (fun y => R y j) (fun y => R y k)) ≤ ε := by
  by_contra! hf
  have hc (s : Finset I) (hs : s.card ≤ m) (k : I) (hk : k ∉ s) :
      condH ν (view R s) (fun y => R y k) + s.card * ε^2/4 ≤ M := by
    induction s using Finset.induction_on with
    | empty => simpa only [empty_condH,card_empty,Nat.cast_zero,zero_mul,zero_div,add_zero]
        using hh k
    | @insert j s hj ih =>
      rw [card_insert_of_notMem hj] at hs ⊢
      have hk' : k ∉ s := fun h => hk (mem_insert_of_mem h)
      have hjk : j ≠ k := fun h => hk (mem_insert.mpr (Or.inl h.symm))
      have hd := dependence_drop ν (view R s) (fun y => R y j) (fun y => R y k)
      rw [condH_equiv ν _ _ (view R (insert j s)) (view_insert R s j)] at hd
      have hlt := pow_le_pow_left₀ hp (hf s j k hs hj hk' hjk).le 2
      push_cast
      linarith only [hd,hlt,ih (by omega) hk']
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (s := univ (α := I)) (by rw [card_univ]; exact hm.le :
    m ≤ (univ : Finset I).card)
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset I).card by rw [card_univ,hs]; exact hm)
  have h := hc s hs.le k hk
  rw [hs] at h
  linarith only [h,he,condH_nn ν (view R s) (fun y => R y k)]

lemma Exchangeable.same (h : Exchangeable ν R) {s : Finset I} {j k : I}
    (hj : j ∉ s) (hk : k ∉ s) {x} (hx : 0 < ν x) :
    (posterior ν (view R s) x).push (fun y => R y j) =
      (posterior ν (view R s) x).push (fun y => R y k) := by
  let σ := Equiv.swap j k
  have hv (y : Ω) : view id s (R y ∘ σ) = view R s y := by
    funext i
    change R y (Equiv.swap j k i) = R y i
    rw [Equiv.swap_apply_of_ne_of_ne (fun he : i.val = j => hj (he ▸ i.property))
      (fun he : i.val = k => hk (he ▸ i.property))]
  apply Law.ext
  intro b
  rw [posterior_push _ _ _ hx,posterior_push _ _ _ hx]
  let f (z : I → B) := @ite ℝ (view id s z = view R s x) (Classical.propDecidable _)
    (if z j = b then 1 else 0) 0
  have he := congrArg (fun p : Law (I → B) => p.E f) (h σ).symm
  rw [E_push,E_push] at he
  simp only [f,hv,Function.comp_apply,σ,Equiv.swap_apply_left] at he
  refine congrArg (fun a => a / (ν.push (view R s) (view R s x))) (he.trans ?_)
  exact ν.E_congr fun y _ => by split_ifs <;> rfl

def reveal (D : ℕ) := ⌈exp (50*(D:ℝ))⌉₊

namespace Scale
variable (h : Scale d D n K L)
include h

lemma reveal_le : (reveal D:ℝ) ≤ exp (51*(D:ℝ)) := by
  have hp : 1 ≤ exp (50*(D:ℝ)) := one_le_exp (by positivity)
  refine (Nat.ceil_lt_add_one (exp_pos _).le).le.trans ?_
  exact (show exp (50*(D:ℝ)) + 1 ≤ 2 * exp (50*(D:ℝ)) by linarith).trans
    (absorb_exp (by linarith only [h.D1]))

lemma room : exp (99*(D:ℝ)) + reveal D ≤ n := by
  have he := h.reveal_le.trans (exp_le_exp.mpr
    (by linarith only [h.D1] : 51*(D:ℝ) ≤ 99*D))
  exact (add_le_add le_rfl he).trans (by
    rw [← two_mul]
    exact (absorb_exp (by linarith only [h.D1])).trans h.hn₀)

lemma reveal_lt : reveal D < n := by
  exact Nat.cast_lt.mp (by linarith only [h.room,exp_pos (99*(D:ℝ))] : (reveal D:ℝ) < n)

lemma enough : 4 * exp (D:ℝ) < (reveal D:ℝ) * exp (-23*(D:ℝ))^2 := by
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _))
  rw [sq,← exp_add,← exp_add]
  exact absorb_exp_lt (by linarith only [h.large])

end Scale
end LogRank.MarkedRows
