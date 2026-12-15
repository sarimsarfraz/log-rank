module

public import LogRank.GroupEntropy.Bound
public import LogRank.GroupShared

/-!
# From probability products to additive keys

A key can carry more information than the product law and may take
values in an infinite commutative monoid. The only requirement is that
the total key determines the product law.
-/

@[expose] public section
noncomputable section

namespace LogRank.GroupEntropy

open Entropy Entropy.Law Finset Real
open scoped Classical

variable {A T M : Type} [Fintype A] [Fusion A] [AddCommMonoid M]

/-- The key sum determines the (deterministic) probability convolution. -/
def Decodes (key : A → M) : Prop :=
  ∃ f : M → Law A, ∀ (I : Type) [Fintype I] (x : I → A), f (∑ j, key (x j)) = product x

theorem toMul_sum {N I : Type} [CommMonoid N] (s : Finset I) (f : I → N) :
    Additive.toMul (∑ i ∈ s, Additive.ofMul (f i)) = ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; rfl
  | @insert i s h ih =>
    rw [sum_insert h,prod_insert h,← ih]
    rfl

def lawKey (a : A) : Additive (Law A) := Additive.ofMul (atom a)

theorem lawKey_decodes : Decodes (lawKey (A := A)) :=
  ⟨Additive.toMul,fun _ _ x => toMul_sum univ (fun j => atom (x j))⟩

/-- One designated draw and the other n−1 draws. -/
def keyEntropy (key : A → M) (p : Law A) (n : ℕ) : ℝ :=
  condH p (p.samples (Fin (n-1))) (fun a y => key a + ∑ j, key (y j))

theorem Decodes.keyEntropy_le {key : A → M} (hk : Decodes key) (p : Law A) (n : ℕ) :
    keyEntropy key p n ≤ loss p (n-1) := by
  obtain ⟨f,hf⟩ := hk
  refine condH_map _ _ _ _ f fun a y => ?_
  have h := hf (Fin (n-1+1)) (Fin.cons a y)
  rw [Fin.sum_univ_succ,product_cons] at h
  simpa only [Fin.cons_zero,Fin.cons_succ,state] using h.symm

theorem Decodes.lists {key : A → M} (hk : Decodes key) (p : Law A)
    {n R : ℕ} {ε : ℝ} (hR : 1 < R) (he : loss p (n-1) ≤ log (R:ℝ) * ε) :
    KeyLists key p n R ε := by
  obtain ⟨f,hf⟩ := hk
  have hR' : 1 < (R:ℝ) := by exact_mod_cast hR
  obtain ⟨L,hL,hfail⟩ := observation_lists p (p.samples (Fin (n-1))) state R
    (by linarith) (log_pos hR') he
  intro I _ _ hI i
  refine ⟨fun z => L (f z),fun _ => hL _,?_⟩
  have hi := iid_joint p hI i (fun a z => if a ∈ L z then (0:ℝ) else 1)
  have hl := hi.trans_le hfail
  change (∑ x : I → A, if x i ∈ L (f (∑ j, key (x j))) then (0:ℝ) else iid p x) ≤ ε
  simp only [hf]
  simpa only [E,samples_apply,iid,mul_ite,mul_zero,mul_one] using hl

variable (D : Degrees A) (R : Restrictions A T) {key : A → M}
  (p : Law A) {d n : ℕ} {C K : ℝ} {μ : A → ℝ} {S : Finset A}

theorem key_entropy (hk : Decodes key) (hd : 1 ≤ d) (hC : 0 ≤ C) (hK : threshold d C ≤ K)
    (hs : ∀ x, μ x ≠ 0 → x ∈ S) (hsize : (∑ x ∈ S, D.dim x : ℕ) ≤ K^d)
    (hnf : R.NoFold μ S K K⁻¹) (hdom : ∀ x, p x ≤ C * μ x) (hn : 1 ≤ n) :
    keyEntropy key p n ≤ (400*d^2 : ℕ) * log (2 * (n:ℝ)) :=
  (hk.keyEntropy_le p n).trans (factor_entropy D R p hd hC hK hs hsize hnf hdom n hn)

theorem lists_of_loss (hk : Decodes key) (hn : 1 ≤ n)
    (h : loss p (n-1) ≤ (400*d^2 : ℕ) * log (2 * (n:ℝ)))
    {e : ℕ} (he : 1 ≤ e) {ε : ℝ} (hε : ((400*d^2 : ℕ):ℝ) ≤ e * ε) :
    KeyLists key p n ((2*n)^e) ε := by
  refine hk.lists p (one_lt_pow₀ (by omega) (by omega)) (h.trans ?_)
  rw [Nat.cast_pow,log_pow,Nat.cast_mul 2 n,Nat.cast_ofNat,mul_right_comm (e:ℝ)]
  exact mul_le_mul_of_nonneg_right hε (log_double_pos hn).le

/-- An explicit exponent e for arbitrary allowed error. -/
theorem key_lists (hk : Decodes key) (hd : 1 ≤ d) (hC : 0 ≤ C) (hK : threshold d C ≤ K)
    (hs : ∀ x, μ x ≠ 0 → x ∈ S) (hsize : (∑ x ∈ S, D.dim x : ℕ) ≤ K^d)
    (hnf : R.NoFold μ S K K⁻¹) (hdom : ∀ x, p x ≤ C * μ x) (hn : 1 ≤ n)
    {e : ℕ} (he : 1 ≤ e) {ε : ℝ} (hε : ((400*d^2 : ℕ):ℝ) ≤ e * ε) :
    KeyLists key p n ((2*n)^e) ε :=
  lists_of_loss p hk hn (factor_entropy D R p hd hC hK hs hsize hnf hdom n hn) he hε

theorem key_lists_sixteenth (hk : Decodes key) (hd : 1 ≤ d)
    (hC : 0 ≤ C) (hK : threshold d C ≤ K)
    (hs : ∀ x, μ x ≠ 0 → x ∈ S) (hsize : (∑ x ∈ S, D.dim x : ℕ) ≤ K^d)
    (hnf : R.NoFold μ S K K⁻¹) (hdom : ∀ x, p x ≤ C * μ x) (hn : 1 ≤ n) :
    KeyLists key p n ((2*n)^(6400*d^2)) (1/16) := by
  refine key_lists D R p hk hd hC hK hs hsize hnf hdom hn (by nlinarith) ?_
  push_cast
  linarith

end LogRank.GroupEntropy
