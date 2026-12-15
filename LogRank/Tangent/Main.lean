module
public import LogRank.Tangent.Locus
public import LogRank.Products.Protocol
public import LogRank.PowersPeel.Cost

/-! Deterministic public-output communication under a column fourth-moment bound. -/
@[expose] public section
noncomputable section
namespace LogRank.Tangent
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]
  {p : Law Y} {y : Y → ι → ℝ} {L : ℝ}


omit [Fintype X] [Fintype Y] in
lemma send_names {Z : Type} [Fintype Z] (g : Z → Y → Bool) (a : X → Z) :
    Protocol (fun x j => g (a x) j) (1 + Nat.clog 2 (Fintype.card Z)) := by
  let e := Fintype.equivFin Z
  have h (i : Fin (Fintype.card Z)) : Protocol (fun _ : X => g (e.symm i)) 1 :=
    Protocol.bob (g (e.symm i)) (fun b _ _ => b) 0 (fun _ => .leaf _ _)
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using
    Protocol.select (e ∘ a) (fun i _ => g (e.symm i)) h

lemma code_length {m : ℕ} {B : ℝ} (hm : 0 < m) (hb : log ((m:ℝ)/2) ≤ B) :
    ((1 + Nat.clog 2 m : ℕ):ℝ) ≤ 4 + 2*B := by
  rw [Nat.cast_add,Nat.cast_one]
  rw [log_div (by positivity) (by norm_num)] at hb
  linarith [PowersPeel.clog_bound hm,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

omit [Fintype X] in
theorem sign_protocol (f : X → Y → Bool) (s : X → ι → ℝ)
    (he : ∀ i j, LogRank.sign (f i j) = s i ⬝ᵥ y j)
    (hp : White p y) (h : Quadratic p y L)
    (hr : 2 ≤ Fintype.card ι) (hL : 0 ≤ L) :
    ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ 4 + 48*L*log (2+(Fintype.card ι:ℝ)/L)^2 := by
  cases isEmpty_or_nonempty X with
  | inl hh =>
    have : f = (fun _ _ => false) := funext fun i => isEmptyElim i
    rw [this]
    exact ⟨0,.leaf false _,by rw [Nat.cast_zero]; positivity⟩
  | inr hh =>
    have hx (i : X) : s i ∈ locus y := by
      intro j
      rw [← he]
      cases f i j <;> norm_num [LogRank.sign]
    obtain ⟨hf,_,hb⟩ := sign_cardinality hp h hr ⟨_,hx (Classical.arbitrary X)⟩
    let := hf.fintype
    let a : X → locus y := fun i => ⟨s i,hx i⟩
    let g : locus y → Y → Bool := fun x j => decide (x.val ⬝ᵥ y j = 1)
    have hg : (fun i j => g (a i) j) = f := by
      ext i j
      change decide (s i ⬝ᵥ y j = 1) = _
      rw [← he]
      cases f i j <;> norm_num [LogRank.sign]
    have hn : Nonempty (locus y) := hh.map a
    rw [Nat.card_eq_fintype_card] at hb
    refine ⟨_,hg ▸ send_names g a,?_⟩
    exact (code_length Fintype.card_pos hb).trans_eq (by ring)

end LogRank.Tangent
