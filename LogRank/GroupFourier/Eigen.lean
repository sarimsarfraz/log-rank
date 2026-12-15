module

public import LogRank.GroupFourier.Twosided
public import LogRank.Orders

/-!
# Orders of all eigenvalues of active irreducibles

A cyclic Fourier projection with a given eigenvalue acts as the identity
on its eigenspace. It therefore survives in some two-sided cyclic slice
of the original sign function. The slice has rank at most the original
rank, so rationality bounds the order of the eigenvalue.
-/
@[expose] public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Matrix Classical
open Finset
namespace LogRank.GroupEntropy.Table

variable {G A : Type} [Group G] [Fintype G] [Fintype A] (P : Table G A)


local instance ord_ne (g : G) : NeZero (orderOf g) := ⟨(orderOf_pos g).ne'⟩

private lemma pow_mod {z : ℂ} {m : ℕ} (h : z ^ m = 1) (n : ℕ) :
    z ^ (n % m) = z ^ n := by
  calc
    _ = z ^ (n % m + m * (n / m)) := by rw [pow_add, pow_mul, h, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

def eigenChar {m : ℕ} [NeZero m] (z : ℂ) (h : z^m = 1) : AddChar (ZMod m) ℂ where
  toFun x := z ^ x.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [ZMod.val_add, pow_mod h, pow_add]

lemma eigenChar_one {m : ℕ} [NeZero m] (z : ℂ) (h : z^m = 1) : eigenChar z h 1 = z := by
  have hh := ZMod.val_natCast m 1
  rw [Nat.cast_one] at hh
  change z ^ (1 : ZMod m).val = _
  rw [hh, pow_mod h, pow_one]

def cycle (f : G → Bool) (g x y : G) (t : ZMod (orderOf g)) : Bool :=
  f (x * (g ^ t.val * y))

lemma cycle_rank (f : G → Bool) (g x y : G) :
    sparsity (cycle f g x y) ≤ (productMatrix f).rank := by
  have h : additionMatrix (cycle f g x y) =
      (productMatrix f).submatrix (fun i : ZMod (orderOf g) => x * g ^ i.val)
        (fun j : ZMod (orderOf g) => g ^ j.val * y) := by
    ext i j
    simp [cycle, additionMatrix, productMatrix, ZMod.val_add, pow_mod_orderOf,
      pow_add, mul_assoc]
  rw [← rank_identity, h]
  exact Matrix.rank_submatrix_le _ _ _

lemma eigen_power (a : A) (g : G) (z : ℂ) (v : Fin (P.dim a) → ℂ)
    (he : (P.rep a).mat g *ᵥ v = z • v) (n : ℕ) :
    (P.rep a).mat (g ^ n) *ᵥ v = z ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, ih, smul_smul, pow_succ']

lemma eigen_root (a : A) (g : G) (z : ℂ) (v : Fin (P.dim a) → ℂ) (hv : v ≠ 0)
    (he : (P.rep a).mat g *ᵥ v = z • v) : z ^ orderOf g = 1 := by
  have h := P.eigen_power a g z v he (orderOf g)
  rw [pow_orderOf_eq_one, map_one, Matrix.one_mulVec] at h
  exact smul_left_injective ℂ hv (h.symm.trans (one_smul _ _).symm)

lemma eigen_supported (f : G → Bool) (a : A) (ha : a ∈ P.active (value f))
    (g : G) (z : ℂ) (v : Fin (P.dim a) → ℂ) (hv : v ≠ 0)
    (he : (P.rep a).mat g *ᵥ v = z • v) (hz : z ^ orderOf g = 1) :
    ∃ x y, eigenChar z hz ∈ support (cycle f g x y) := by
  let χ := eigenChar z hz
  by_contra! hn
  have h (x y : G) : (∑ i : ZMod (orderOf g), conj (χ i) * value f (x * (g ^ i.val * y))) = 0 := by
    have h₀ : coeff (cycle f g x y) χ = 0 := not_ne_iff.mp (mt mem_support.mpr (hn x y))
    rw [coeff, div_eq_zero_iff] at h₀
    simpa only [cycle, value, mul_comm (conj _)] using
      h₀.resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h₀ := P.transfer_relation (value f) a ha
    (fun i : ZMod (orderOf g) => g ^ i.val) (fun i => conj (χ i)) h
  have h₁ := congrArg (fun M => M *ᵥ v) h₀
  rw [Matrix.sum_mulVec, Matrix.zero_mulVec] at h₁
  have hunit (i : ZMod (orderOf g)) : conj (χ i) * z ^ i.val = 1 := by
    change conj (χ i) * χ i = 1
    rw [Complex.conj_mul', AddChar.norm_apply]
    norm_num
  simp only [Matrix.smul_mulVec, P.eigen_power a g z v he, smul_smul, hunit, one_smul,
    sum_const, card_univ] at h₁
  exact (smul_ne_zero Fintype.card_ne_zero hv) h₁

theorem eigen_order (f : G → Bool) (a : A) (ha : a ∈ P.active (value f))
    (g : G) (z : ℂ) (v : Fin (P.dim a) → ℂ) (hv : v ≠ 0)
    (he : (P.rep a).mat g *ᵥ v = z • v) :
    IsOfFinOrder z ∧ orderOf z ≤ 2 * (productMatrix f).rank ^ 2 := by
  have hz := P.eigen_root a g z v hv he
  let χ := eigenChar z hz
  obtain ⟨x,y,hxy⟩ := P.eigen_supported f a ha g z v hv he hz
  have hx : z ^ addOrderOf χ = 1 := by
    have h : χ 1 = z := eigenChar_one z hz
    rw [← h, ← AddChar.nsmul_apply, addOrderOf_nsmul_eq_zero, AddChar.zero_apply]
  exact ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_,orderOf_pos g,hz⟩,
    (orderOf_le_of_pow_eq_one (addOrderOf_pos χ) hx).trans ((support_order _ χ hxy).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cycle_rank f g x y) _)))⟩

end LogRank.GroupEntropy.Table
