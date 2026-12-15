module

public import LogRank.MixedSampling.Degree

/-!
# Fractional sensitive-block obstruction for arbitrary finite lists
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedSampling
open Finset
open scoped Classical

variable {I B : Type} [DecidableEq I] [Fintype B] [Nonempty B]

/-- A finite distribution of sensitive blocks with small coordinate
frequencies would give too many switches in a low-degree Boolean function. -/
theorem sensitive (S : Finset (Finset I)) (c : Finset I → ℝ) (b : ℝ)
    (Z T : Finset I) (A : B → Finset I) {d m q : ℕ}
    (hS : S.card ≤ 2^d) (hZ : Z ⊆ T) (hA : ∀ j, A j ⊆ T)
    (hv : ∀ U ⊆ T, value S c b U = 0 ∨ value S c b U = 1)
    (hs : ∀ j, value S c b (Z ∪ A j) ≠ value S c b Z)
    (ha : ∀ i, (univ.filter fun j => i ∈ A j).card ≤ q)
    (hq : 4 * m * q ≤ Fintype.card B) : m ≤ d^2 := by
  have hk : 4 * Fintype.card (Fin m) * q ≤ Fintype.card B := by simpa using hq
  obtain ⟨x,hx⟩ := choose_switches A ha hk S Z
    (n := d+1) (hS.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self d)))
  have he := switched_degree S c b Z (A ∘ x) univ hx
  have hL (L : Finset (Fin m)) : Z ∪ L.biUnion (A ∘ x) ⊆ T := by
    refine union_subset hZ ?_
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hi
    exact hA (x j) hj
  have hflip (j : Fin m) (_ : j ∈ univ) :
      switched S c b Z (A ∘ x) {j} ≠ switched S c b Z (A ∘ x) ∅ := by
    simpa [switched] using hs (x j)
  have h := sensitivity univ _ (fun L _ => hv _ (hL L)) hflip he
  simpa using h

def quota (d : ℕ) := 40 * d

theorem quota_bound {d : ℕ} (hd : 1 ≤ d) : 4 * (d^2+1) * quota d ≤ t d := by
  have h : 1 ≤ d^2 := Nat.one_le_pow _ _ hd
  unfold t M quota
  have hh := Nat.mul_le_mul_left d h
  nlinarith

#print axioms sensitive

end LogRank.MixedSampling
