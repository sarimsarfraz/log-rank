module
public import LogRank.CharacterMonoid.Eigen
public import LogRank.Sections.Fixed
public import LogRank.Solvable.Fold.Spec
public import LogRank.MonoidHeat.Spec
public import LogRank.Stretched.Events

/-!
# Uniform tests for products of bounded length

The no-fold test applies to ordinary subgroups. A violated test can
later be refined to a subnormal subgroup before taking a restriction.
All subgroup costs and entropy units in this module use natural logs.
-/

@[expose] public section
noncomputable section
namespace LogRank.CharacterMonoid
open GroupEntropy Interaction Finset
open scoped Matrix Kronecker ComplexConjugate Classical

variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
open Entropy Tensor Real
open scoped Classical
variable {r n : ℕ} {K : ℝ} {S : Finset A} {μ : Law A} {H : Subgroup G}


/-- Solvability implies the section hypothesis at every scale. -/
instance [Group.IsSolvable G] {t : ℝ} : Fact (Sections.Small G t) :=
  ⟨Sections.Small.solvable⟩

def letters (P : Table G A) (μ : Law A) : Law (Key P) := μ.push Key.letter

structure Data (P : Table G A) (μ : Law A) (S : Finset A) (r : ℕ) (K : ℝ) : Prop where
  big : 1000 ≤ K
  rank : 1 ≤ r
  small : log r ≤ K^2
  count : S.card ≤ r
  supported : ∀ a, 0 < μ a → a ∈ S
  degree : ∀ a ∈ S, P.dim a ≤ r
  orders : ∀ a ∈ S, OrderBound (P.rep a) (2*r^2)
  tests : P.DegreeNoFold μ S (K^500) (K^500)⁻¹

/-- An irreducible label with bounds for a word of length n. -/
def Sized (P : Table G A) (r n : ℕ) (a : A) : Prop :=
  P.dim a ≤ r^n ∧ OrderBound (P.rep a) ((2*r^2)^n)

def Good (H : Subgroup G) (r n : ℕ) (x : Key P) : Prop :=
  ∃ a, x = Key.letter a ∧ Sized P r n a ∧ ((P.rep a).restrict H).Scalar

lemma scaled {u : ℝ} {a b : ℕ} (hk : 1 ≤ K) (hc : u ≤ K) (hab : a < b) :
    u * K^a ≤ K^b := by
  have h0 : 0 < K := zero_lt_one.trans_le hk
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ K^a)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ hk hab)

namespace Data
variable (h : Data P μ S r K)
include h

theorem hk : 1 ≤ K := by linarith only [h.big]

theorem pos : 0 < K := zero_lt_one.trans_le h.hk

theorem single {a : A} (ha : a ∈ S) : Sized P r 1 a := by
  simpa only [Sized,pow_one] using And.intro (h.degree a ha) (h.orders a ha)

theorem length_one : (1:ℝ) ≤ K^3 := one_le_pow₀ h.hk

theorem dim_power {a : ℕ} (ha : 1 ≤ a) (hu : a ≤ r^n) (hn : (n:ℝ) ≤ K^3) :
    log a ≤ K^5 := by
  have hk := h.pos
  refine (Solvable.log_mono_nat ha hu).trans ?_
  rw [Nat.cast_pow,log_pow]
  exact (mul_le_mul hn h.small (log_natCast_nonneg _) (by positivity)).trans_eq (by ring)

theorem degree_permitted {a : A} (ha : P.dim a ≤ r^n) (hn : (n:ℝ) ≤ K^3)
    (hg : ((P.rep a).restrict H).Scalar) : Permitted (P.rep a) H (K^7) := by
  refine ⟨?_,hg⟩
  rw [Fintype.card_fin]
  have hp : 0 < P.dim a := P.pos a
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_pow]
  push_cast
  exact (mul_le_mul_of_nonneg_left (h.dim_power hp ha hn) (by norm_num)).trans
    (scaled h.hk (by linarith only [h.big]) (by decide))

theorem limit (hn : (n:ℝ) ≤ K^3) : log (((2*r^2)^n : ℕ):ℝ) ≤ K^7 := by
  have hr : 0 < r := h.rank
  have hk := h.pos
  have ht : log ((2:ℝ)*r^2) ≤ 3*K^2 := by
    rw [log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    linarith only [h.small,one_le_pow₀ h.hk (n:=2),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [log_pow]
  refine (mul_le_mul hn ht (log_nonneg ?_) (by positivity)).trans ?_
  · exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (Nat.one_le_cast.mpr h.rank))
  rw [show K^3*(3*K^2) = 3*K^5 by ring]
  exact scaled h.hk (by linarith only [h.big]) (by decide)

theorem cost : 2*10^27*(K^7)^14 ≤ K^120 := by
  have hk := h.pos
  have hc : 2*10^27 ≤ K^22 := le_trans (by norm_num : (2:ℝ)*10^27 ≤ 1000^22)
    (pow_le_pow_left₀ (by norm_num) h.big _)
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (K^7)^14)).trans_eq (by ring)

theorem pair_size {a b : A} (ha : P.dim a ≤ r^n) (hb : P.dim b ≤ r^n)
    (hn : (n:ℝ) ≤ K^3) : log ((P.dim a + P.dim b : ℕ):ℝ) ≤ K^7 := by
  have hr : 0 < r := h.rank
  refine (Solvable.log_mono_nat (lt_of_lt_of_le (show 0 < P.dim a from P.pos a)
    (Nat.le_add_right _ _)) (Nat.add_le_add ha hb)).trans ?_
  rw [← two_mul,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hl := h.dim_power (one_le_pow₀ h.rank) (le_refl (r^n)) hn
  have h₂ := scaled (a:=5) (b:=7) h.hk (show 2 ≤ K by linarith only [h.big]) (by decide)
  norm_num only [Nat.cast_ofNat]
  linarith only [hl,h₂,one_le_pow₀ h.hk (n:=5),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end Data
end LogRank.CharacterMonoid
