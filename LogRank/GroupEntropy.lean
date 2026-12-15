module

public import LogRank.GroupEntropy.Pairs

/-!
# Uncertainty of a factor in a tensor product

An independent label has conditional entropy at most 400 d² log(2n)
given the character of the tensor product of n draws. Inputs range over
the labels of a complete finite unitary character table. The group need
not be abelian. The restriction and growth hypotheses are stated below.

The underlying information estimate uses only a commutative probability
convolution, a degree bound and explicit rules for restricting factors.
See GroupEntropy.factor_entropy and GroupEntropy.key_lists for the
abstract versions.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy.Table

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)

/-- Entropy of the first label given the unnormalized product character.
The other n−1 labels have independent law p. -/
def characterEntropy (p : Law A) (n : ℕ) : ℝ :=
  condH p (p.samples (Fin (n-1))) (fun a y g => P.chi a g * ∏ i, P.chi (y i) g)

variable {μ : A → ℝ} {S : Finset A} {d n : ℕ} {K C B : ℝ}

/-- Finite form of the uncertainty lemma for a tensor factor.
The threshold on K does not depend on n. -/
theorem character_entropy (hd : 1 ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : threshold d C ≤ K) (hs : ∀ a, μ a ≠ 0 → a ∈ S)
    (hsize : (∑ a ∈ S, P.dim a : ℕ) ≤ K^d)
    (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    (p : Law A) (hdom : ∀ a, p a ≤ C * μ a) (hn : 1 ≤ n) :
    P.characterEntropy p n ≤ 400 * (d:ℝ)^2 * log (2 * (n:ℝ)) := by
  let _ : Fusion A := P.fusion
  have h := key_entropy P.degrees P.restrictions p P.key_decodes hd hC hK hs hsize
    (P.restrict_nofold hB hi hnf) hdom hn
  push_cast at h
  refine le_trans ?_ h
  refine condH_map _ _ _ _ Additive.ofMul fun x y => ?_
  apply Additive.toMul.injective
  funext g
  change P.chi x g * Additive.toMul (∑ i, P.key (y i)) g = _
  rw [P.key_sum]
  rfl

/-- Arbitrary miss probability ε with an explicit polynomial list bound. -/
theorem lists (hd : 1 ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : threshold d C ≤ K) (hs : ∀ a, μ a ≠ 0 → a ∈ S)
    (hsize : (∑ a ∈ S, P.dim a : ℕ) ≤ K^d)
    (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    {ν : A → ℝ} (hν : IsLaw ν) (hdom : ∀ a, ν a ≤ C * μ a) (hn : 1 ≤ n)
    {e : ℕ} (he : 1 ≤ e) {ε : ℝ} (hε : 400 * (d:ℝ)^2 ≤ e * ε) :
    KeyLists P.key ν n ((2*n)^e) ε := by
  let _ : Fusion A := P.fusion
  refine key_lists P.degrees P.restrictions ⟨ν,hν.1,hν.2⟩ P.key_decodes hd hC hK hs hsize
    (P.restrict_nofold hB hi hnf) hdom hn he ?_
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using hε

/-- The error and list length used for random padding. -/
theorem short_lists (hd : 1 ≤ d) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hK : threshold d C ≤ K) (hs : ∀ a, μ a ≠ 0 → a ∈ S)
    (hsize : (∑ a ∈ S, P.dim a : ℕ) ≤ K^d)
    (hi : P.SmallImages S B) (hnf : P.NoFold μ S K B)
    {ν : A → ℝ} (hν : IsLaw ν) (hdom : ∀ a, ν a ≤ C * μ a) (hn : 1 ≤ n) :
    KeyLists P.key ν n ((2*n)^(6400*d^2)) (1/16) := by
  let _ : Fusion A := P.fusion
  exact key_lists_sixteenth P.degrees P.restrictions ⟨ν,hν.1,hν.2⟩ P.key_decodes hd hC hK hs
    hsize (P.restrict_nofold hB hi hnf) hdom hn

/-- A list exponent chosen before the number of labels or the table. -/
theorem broad_lists (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ (G A : Type) [Group G] [Fintype G] [Fintype A]
      (P : Table G A) {μ ν : A → ℝ} {S : Finset A} {K C B : ℝ},
      0 ≤ B → 0 ≤ C → threshold d C ≤ K → (∀ a, μ a ≠ 0 → a ∈ S) →
      (∑ a ∈ S, P.dim a : ℕ) ≤ K^d → P.SmallImages S B → P.NoFold μ S K B →
      IsLaw ν → (∀ a, ν a ≤ C * μ a) →
      ∀ n : ℕ, 1 ≤ n → KeyLists P.key ν n ((2*n)^e) ε := by
  obtain ⟨e,he⟩ := exists_nat_gt (400 * (d:ℝ)^2 / ε)
  have he' : 0 < (e:ℝ) := lt_trans (by positivity) he
  have he₁ : 1 ≤ e := Nat.cast_pos.mp he'
  refine ⟨e,he₁,?_⟩
  intro G A _ _ _ P μ ν S K C B hB hC hK hs hsize hi hnf hν hdom n hn
  exact P.lists hd hB hC hK hs hsize hi hnf hν hdom hn he₁ ((div_lt_iff₀ hε).mp he).le

end LogRank.GroupEntropy.Table
