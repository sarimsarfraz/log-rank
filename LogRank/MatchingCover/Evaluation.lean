module
public import LogRank.MatchingCover.Main
public import LogRank.MatchingCover.Compression
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Private affine evaluation on perfect matchings

The two graph inputs are explicit. A triple bound compresses edge
predicates. A short certificate for each input pair then reduces
evaluation to the general finite-output cover protocol.
-/

@[expose] public section
noncomputable section
namespace LogRank.MatchingCover
open Finset Matching
open scoped Classical

variable {V E X Y Z Z' : Type} [Fintype E] {b n : ℕ}

def dim (G : Network V E) := Module.finrank ℝ (vectorSpan ℝ (points G))

def cost (b d : ℕ) := 2904*b^2*(Nat.clog 2 (2+d))^2

def Certificates (G : Network V E) : Prop :=
  ∀ {b : ℕ} {f : Finset E → Fin (b+1)} {M}, Score G f → IsPerfect G M →
    ∃ A ⊆ M, A.card ≤ 3*b ∧ ∀ N, IsPerfect G N → A ⊆ N → f N = f M

abbrev Perfect (G : Network V E) := {M : Finset E // IsPerfect G M}

abbrev Objective (G : Network V E) (b : ℕ) :=
  {f : Finset E → Fin (b+1) // Score G f}

lemma rank_dim (G : Network V E) : rank G ≤ dim G + 1 := by
  refine le_trans (Submodule.finrank_mono ?_) (finrank_vectorSpan_insert_le_set ℝ (points G) 0)
  refine Submodule.span_le.mpr fun x hx => ?_
  have h := vsub_mem_vectorSpan ℝ (s := insert (0 : E → ℝ) (points G))
    (Set.mem_insert_of_mem _ hx) (Set.mem_insert _ _)
  simpa using h

def edgeBudget (r : ℕ) := 40*r^5 + 2*r + 1

lemma log_estimate {r d : ℕ} (hr : r ≤ d+1) :
    Nat.clog 2 (2+edgeBudget r) ≤ 7*Nat.clog 2 (2+d) := by
  let L := Nat.clog 2 (2+d)
  have hl : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have hd : 2+d ≤ 2^L := Nat.le_pow_clog (by decide) _
  have hm {k l : ℕ} (h : k ≤ l) : edgeBudget k ≤ edgeBudget l := by
    unfold edgeBudget
    gcongr
  apply Nat.clog_le_of_le_pow
  change 2 + edgeBudget r ≤ 2^(7*L)
  by_cases h : L = 1
  · rw [h] at hd ⊢
    exact (Nat.add_le_add_left (hm (show r ≤ 1 by omega)) _).trans (by decide)
  by_cases h' : L = 2
  · rw [h'] at hd ⊢
    exact (Nat.add_le_add_left (hm (show r ≤ 3 by omega)) _).trans (by decide)
  have hp : 1 ≤ 2^L := one_le_pow₀ (by decide)
  have hq : 2^L ≤ (2^L)^5 := le_self_pow₀ hp (by decide)
  calc
    _ ≤ 2 + edgeBudget (2^L) := Nat.add_le_add_left (hm (by omega)) _
    _ ≤ 2^6 * (2^L)^5 := by unfold edgeBudget; omega
    _ = 2^(6+L*5) := by rw [pow_add 2 6,pow_mul]
    _ ≤ 2^(7*L) := Nat.pow_le_pow_right (by decide) (by omega)

lemma cost_estimate (G : Network V E) (hb : 1 ≤ b) :
    6*(Nat.clog 2 (2 + (edgeBudget (rank G)+1)^(3*b)*(b+1)))^2 ≤ cost b (dim G) := by
  let R := edgeBudget (rank G)
  let L := Nat.clog 2 (2+dim G)
  have hl : 1 ≤ L := Nat.clog_pos (by decide) (by omega)
  have he : R+1 < 2^(7*L) := by
    have hf : 2+R ≤ 2^(Nat.clog 2 (2+R)) := Nat.le_pow_clog (by decide) _
    have hg := hf.trans (Nat.pow_le_pow_right (by decide) (log_estimate (rank_dim G)))
    change 2+R ≤ 2^(7*L) at hg
    omega
  have hp := Nat.pow_lt_pow_left (n := 3*b) he (by omega)
  have hq : Nat.clog 2 (2+(R+1)^(3*b)*(b+1)) ≤ 22*b*L := by
    apply Nat.clog_le_of_le_pow
    calc
      _ ≤ ((R+1)^(3*b)+1)*(b+1) := by rw [add_mul,one_mul]; omega
      _ ≤ (2^(7*L))^(3*b) * 2^b := Nat.mul_le_mul hp Nat.lt_two_pow_self
      _ = 2^(7*L*(3*b)+b) := by rw [pow_add,pow_mul 2 (7*L)]
      _ ≤ 2^(22*b*L) := by
        apply Nat.pow_le_pow_right (by decide)
        have := Nat.mul_le_mul_left b hl
        ring_nf at this ⊢
        omega
  exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hq 2)).trans_eq
    (by unfold cost L; ring)

lemma decode {f : X → Y → Z} (h : ValueProtocol f n) (u : Z → Z') :
    ValueProtocol (fun x y => u (f x y)) n := by
  induction h with
  | leaf v k => exact .leaf (u v) k
  | alice q H k _ ih => exact .alice q (fun i x y => u (H i x y)) k ih
  | bob q H k _ ih => exact .bob q (fun i x y => u (H i x y)) k ih

lemma pad_value {f : X → Y → Z} {m : ℕ} (h : ValueProtocol f n) (hn : n ≤ m) :
    ValueProtocol f m := by
  induction h generalizing m with
  | leaf v _ => exact .leaf v _
  | alice q H k _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .alice q H m fun i => ih i (by omega)
  | bob q H k _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .bob q H m fun i => ih i (by omega)

variable [Fintype V] (htriple : TripleBound) (G : Network V E) (hcert : Certificates G)
include htriple hcert

/-- Universal evaluation. Alice has a perfect matching, Bob any
bounded integer-valued affine objective, and the value is public. -/
theorem evaluation (hb : 1 ≤ b) :
    ValueProtocol (fun (M : Perfect G) (f : Objective G b) => f.val M.val)
      (cost b (dim G)) := by
  obtain ⟨K,hk,_,hr⟩ := Compression.precise G htriple
  let P (j : E) (M : Perfect G) := decide (j ∈ M.val)
  refine pad_value (certified (m := 3*b) _ K P hk ?_) (cost_estimate G hb)
  intro M f
  obtain ⟨A,ha,hc,he⟩ := hcert f.property M.property
  choose j hj heq using fun e : A => hr e ⟨M,ha e.property⟩
  refine ⟨univ.image j,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact hj e
  · exact card_image_le.trans (by simpa)
  · intro i hi
    obtain ⟨e,_,rfl⟩ := mem_image.mp hi
    exact decide_eq_true ((heq e M).mp (ha e.property))
  intro N hn
  refine he N.val N.property fun e hei => ?_
  let a : A := ⟨e,hei⟩
  exact (heq a N).mpr (of_decide_eq_true (hn _ (mem_image_of_mem j (mem_univ a))))

/-- Neither private input is required to be the matching or objective
itself. Additional information on either side is unrestricted. -/
theorem evaluate_maps (hb : 1 ≤ b) (M : X → Finset E) (f : Y → Finset E → Fin (b+1))
    (hm : ∀ x, IsPerfect G (M x)) (hf : ∀ y, Score G (f y)) :
    ValueProtocol (fun x y => f y (M x)) (cost b (dim G)) :=
  (evaluation htriple G hcert hb).precomp
    (fun x => ⟨M x,hm x⟩) (fun y => ⟨f y,hf y⟩)

end LogRank.MatchingCover
