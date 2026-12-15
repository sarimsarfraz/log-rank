module

public import LogRank.Rank
public import LogRank.TangentRun.Complete
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Order

/-!
# The factor two for exact communication

A matrix W indexed by (x,a) and (y,b) stores the bipartite pure state for
each classical input pair in one block. Local linear injections preserve
the rank of this whole matrix. Sending a qubit reshapes it. The same
laws hold with any subset of entire input blocks set to zero.

The two ranks, with and without the zeroing, allow a direct calculation
of the cost of uncomputation. No hypothesis about the rank of the shared
state other than positivity enters the final estimate.
-/

@[expose] public section
noncomputable section
namespace ExactCommunication

open Matrix
open scoped Classical Kronecker ComplexOrder

variable {I J X Y A B : Type}

section Rank

private theorem rank_add [Fintype I] [Fintype J] (M N : Matrix I J ℂ) :
    (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  apply le_trans _ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  apply Submodule.finrank_mono
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_sup.mpr ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, rfl⟩

private theorem diag_product [Fintype I] [Fintype J] (a : I → ℂ) (b : J → ℂ) :
    (diagonal a ⊗ₖ diagonal b).rank = (diagonal a).rank * (diagonal b).rank := by
  rw [diagonal_kronecker_diagonal, rank_diagonal, rank_diagonal, rank_diagonal]
  simp only [mul_ne_zero_iff]
  rw [Fintype.card_congr (Equiv.subtypeProdEquivProd
    (p := fun i => a i ≠ 0) (q := fun j => b j ≠ 0)), Fintype.card_prod]

private theorem square_product [Fintype I] [Fintype J] (M : Matrix I I ℂ) (N : Matrix J J ℂ) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  obtain ⟨L, R, a, ha⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  obtain ⟨P, Q, b, hb⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec N
  have h (T : Type) [Fintype T] (U : List (TransvectionStruct T ℂ)) :
      (U.map TransvectionStruct.toMatrix).prod.det ≠ 0 := by
    rw [TransvectionStruct.det_toMatrix_prod]
    exact one_ne_zero
  have k (U : List (TransvectionStruct I ℂ)) (V : List (TransvectionStruct J ℂ)) :
      ((U.map TransvectionStruct.toMatrix).prod ⊗ₖ
        (V.map TransvectionStruct.toMatrix).prod).det ≠ 0 := by
    rw [det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ (h _ _)) (pow_ne_zero _ (h _ _))
  rw [ha, hb, mul_kronecker_mul, mul_kronecker_mul, rank_mul_eq_left_of_det_ne_zero _ _ (k R Q),
    rank_mul_eq_right_of_det_ne_zero _ _ (k L P), rank_mul_eq_left_of_det_ne_zero _ _ (h _ R),
    rank_mul_eq_right_of_det_ne_zero _ _ (h _ L), rank_mul_eq_left_of_det_ne_zero _ _ (h _ Q),
    rank_mul_eq_right_of_det_ne_zero _ _ (h _ P), diag_product]

/-- Multiplicativity of Schmidt rank, including rectangular matrices. -/
theorem rank_product [Fintype I] [Fintype J] [Fintype A] [Fintype B]
    (M : Matrix I J ℂ) (N : Matrix A B ℂ) :
    (M ⊗ₖ N).rank = M.rank * N.rank := by
  rw [← rank_conjTranspose_mul_self (M ⊗ₖ N), conjTranspose_kronecker,
    ← mul_kronecker_mul, square_product, rank_conjTranspose_mul_self, rank_conjTranspose_mul_self]

/-- A rectangular real matrix has the same rank after extending the scalars. -/
theorem rank_real [Fintype I] [Fintype J] (M : Matrix I J ℝ) :
    (M.map Complex.ofRealHom).rank = M.rank := by
  have e : (M.map Complex.ofRealHom)ᴴ = Mᵀ.map Complex.ofRealHom := by
    ext i j
    simp
  rw [← rank_conjTranspose_mul_self, e, ← Matrix.map_mul, ← RingHom.mapMatrix_apply,
    LogRank.rank_complexify, rank_transpose_mul_self]

end Rank

/-- Entries of a joint state across a superposition of classical input pairs. -/
abbrev State (X Y A B : Type) := Matrix (X × A) (Y × B) ℂ

/-- Retain exactly those input blocks where the prescribed output is true. -/
def mask (f : X → Y → Bool) (W : State X Y A B) : State X Y A B :=
  Matrix.of fun i j => if f i.1 j.1 then W i j else 0

/-- Move one two-dimensional tensor factor from Alice to Bob. -/
def send (W : State X Y (A × Bool) B) : State X Y A (Bool × B) :=
  Matrix.of fun i j => W (i.1, i.2, j.2.1) (j.1, j.2.2)

/-- The same wire, transmitted in the opposite direction. -/
def back (W : State X Y A (Bool × B)) : State X Y (A × Bool) B :=
  Matrix.of fun i j => W (i.1, i.2.1) (j.1, i.2.2, j.2)

section Wire

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Restrict the old row to one value of the qubit and pad the new columns with zeros. -/
theorem rank_send (W : State X Y (A × Bool) B) :
    (send W).rank ≤ 2 * W.rank := by
  let U (b : Bool) : State X Y A (Bool × B) :=
    W.submatrix (fun i => (i.1, i.2, b)) (fun j => (j.1, j.2.2))
  let D (b : Bool) := diagonal fun j : Y × (Bool × B) => if j.2.1 = b then (1 : ℂ) else 0
  have bound (b) : (U b * D b).rank ≤ W.rank :=
    (rank_mul_le_left _ _).trans (rank_submatrix_le _ _ _)
  have split : send W = U false * D false + U true * D true := by
    ext i j
    cases h : j.2.1 <;> simp [send, U, D, mul_diagonal, h]
  rw [split, two_mul]
  exact (rank_add _ _).trans (Nat.add_le_add (bound false) (bound true))

theorem rank_back (W : State X Y A (Bool × B)) :
    (back W).rank ≤ 2 * W.rank := by
  let U (b : Bool) : State X Y (A × Bool) B :=
    W.submatrix (fun i => (i.1, i.2.1)) (fun j => (j.1, b, j.2))
  let D (b : Bool) := diagonal fun i : X × (A × Bool) => if i.2.2 = b then (1 : ℂ) else 0
  have bound (b) : (D b * U b).rank ≤ W.rank :=
    (rank_mul_le_right _ _).trans (rank_submatrix_le _ _ _)
  have split : back W = D false * U false + D true * U true := by
    ext i j
    cases h : i.2.2 <;> simp [back, U, D, diagonal_mul, h]
  rw [split, two_mul]
  exact (rank_add _ _).trans (Nat.add_le_add (bound false) (bound true))

end Wire

/-- A local map is block diagonal in the input register and may depend on it. -/
def localMap (L : Matrix (X × A) (X × I) ℂ) : Prop :=
  ∀ i j, i.1 ≠ j.1 → L i j = 0

private lemma mask_left [Fintype X] [Fintype A] (f : X → Y → Bool) (W : State X Y A B)
    {L : Matrix (X × I) (X × A) ℂ} (hl : localMap L) :
    mask f (L * W) = L * mask f W := by
  ext i j
  simp only [mask, of_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : i.1 = k.1
  · simp [e, mul_ite]
  · simp [hl i k e]

private lemma mask_right [Fintype Y] [Fintype B] (f : X → Y → Bool) (W : State X Y A B)
    {R : Matrix (Y × B) (Y × J) ℂ} (hr : localMap R) :
    mask f (W * R) = mask f W * R := by
  ext i j
  simp only [mask, of_apply, Matrix.mul_apply, Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro k _
  by_cases e : k.1 = j.1
  · simp [e, ite_mul]
  · simp [hr k j e]

/-- A finite, fixed-schedule, coherent protocol with a designated exact output.

Alice acts on rows, Bob on columns. They may extend their workspaces by
isometries. The only operation communicating a qubit is a reassociation
of its two basis coordinates. At the output a local map extracts exactly
the blocks with answer one, as the projector onto the output bit does
in an exact protocol. We allow any such local linear readout.
-/
inductive Protocol (f : X → Y → Bool) [Fintype X] [Fintype Y] :
    {A B : Type} → [Fintype A] → [Fintype B] → State X Y A B → ℕ → Prop where
  | readA {A B : Type} [Fintype A] [Fintype B] (W : State X Y A B)
      (P : Matrix (X × A) (X × A) ℂ) (hp : localMap P) (he : P * W = mask f W) :
      Protocol f W 0
  | readB {A B : Type} [Fintype A] [Fintype B] (W : State X Y A B)
      (P : Matrix (Y × B) (Y × B) ℂ) (hp : localMap P) (he : W * P = mask f W) :
      Protocol f W 0
  | alice {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {q : ℕ} (W : State X Y A B)
      (L : Matrix (X × I) (X × A) ℂ) (hl : localMap L) (hi : Lᴴ * L = 1)
      (next : Protocol f (L * W) q) : Protocol f W q
  | bob {A B J : Type} [Fintype A] [Fintype B] [Fintype J] {q : ℕ} (W : State X Y A B)
      (R : Matrix (Y × B) (Y × J) ℂ) (hr : localMap R) (hi : R * Rᴴ = 1)
      (next : Protocol f (W * R) q) : Protocol f W q
  | toBob {A B : Type} [Fintype A] [Fintype B] {q : ℕ} (W : State X Y (A × Bool) B)
      (next : Protocol f (send W) q) : Protocol f W (q+1)
  | toAlice {A B : Type} [Fintype A] [Fintype B] {q : ℕ} (W : State X Y A (Bool × B))
      (next : Protocol f (back W) q) : Protocol f W (q+1)

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] {f : X → Y → Bool} {q : ℕ}

private lemma step {r t u v : ℕ} (a : r ≤ 2 * t) (b : t ≤ u * 2^(2*q))
    (c : u ≤ 2 * v) : r ≤ v * 2^(2*(q+1)) := by
  calc
    r ≤ 2 * (2 * v * 2^(2*q)) :=
      a.trans (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_right _ c)))
    _ = _ := by rw [Nat.mul_add, pow_add]; ring

/-- Each qubit costs one factor two for the forward state and one for its masked return. -/
theorem Protocol.rank_bound {W : State X Y A B} (p : Protocol f W q) :
    (mask f W).rank ≤ W.rank * 2^(2*q) := by
  induction p with
  | readA W P _ he =>
    rw [← he, Nat.mul_zero, pow_zero, Nat.mul_one]
    exact rank_mul_le_right _ _
  | readB W P _ he =>
    rw [← he, Nat.mul_zero, pow_zero, Nat.mul_one]
    exact rank_mul_le_left _ _
  | alice W L hl hi _ ih =>
    rw [mask_left f W hl] at ih
    have de : mask f W = Lᴴ * (L * mask f W) := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]
    rw [de]
    exact (rank_mul_le_right _ _).trans
      (ih.trans (Nat.mul_le_mul_right _ (rank_mul_le_right _ _)))
  | bob W R hr hi _ ih =>
    rw [mask_right f W hr] at ih
    have de : mask f W = mask f W * R * Rᴴ := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]
    rw [de]
    exact (rank_mul_le_left _ _).trans
      (ih.trans (Nat.mul_le_mul_right _ (rank_mul_le_left _ _)))
  | toBob W _ ih => exact step (rank_back (mask f (send W))) ih (rank_send W)
  | toAlice W _ ih => exact step (rank_send (mask f (back W))) ih (rank_back W)

/-- Initially all input blocks have the same shared pure state. -/
def initial (X Y : Type) (S : Matrix A B ℂ) : State X Y A B :=
  S.submatrix Prod.snd Prod.snd

private lemma positive_rank (S : Matrix A B ℂ) (hs : S ≠ 0) : 0 < S.rank := by
  apply Nat.pos_of_ne_zero
  intro hz
  rw [rank_eq_finrank_span_cols] at hz
  apply hs
  ext i j
  have hm : S.col j ∈ Submodule.span ℂ (Set.range S.col) :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hm
  exact congrFun hm i

/-- Exact protocols from any nonzero shared state have real zero-one rank at most 2^(2q). -/
theorem rank_bound (S : Matrix A B ℂ) (hs : S ≠ 0) (p : Protocol f (initial X Y S) q) :
    (Matrix.of fun x y => if f x y then (1 : ℝ) else 0).rank ≤ 2^(2*q) := by
  let M : Matrix X Y ℝ := Matrix.of fun x y => if f x y then 1 else 0
  have e : mask f (initial X Y S) = (M.map Complex.ofRealHom) ⊗ₖ S := by
    ext i j
    cases hf : f i.1 j.1 <;> simp [mask, initial, M, hf]
  have h := p.rank_bound
  rw [e, rank_product, rank_real] at h
  have h0 : (initial X Y S).rank ≤ S.rank := rank_submatrix_le _ _ _
  apply Nat.le_of_mul_le_mul_right _ (positive_rank S hs)
  rw [Nat.mul_comm (2^(2*q)) S.rank]
  exact h.trans (Nat.mul_le_mul_right _ h0)


open LogRank.PaperAudit Real

private lemma rank_cost (r q : ℕ) (hq : 1 ≤ q) (hr : r ≤ 2^(2*q)) :
    log (2 + (r : ℝ)) ≤ (3 * log 2) * (q : ℝ) := by
  have h : 2 + r ≤ 2^(3*q) := by
    have h₂ : 2 ≤ 2^(2*q) := by
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ 2*q by omega)
    calc
      2 + r ≤ 2^(2*q) + 2^(2*q) := Nat.add_le_add h₂ hr
      _ = 2^(2*q+1) := by rw [pow_succ]; omega
      _ ≤ 2^(3*q) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ log ((2 : ℝ)^(3*q)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast h)
    _ = _ := by rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]; ring

/-- If the qubit budget is zero, the rank is at most one. One column and
one answer bit give the common-output cost bound even in the empty cases. -/
theorem at_zero (S : Matrix A B ℂ) (hs : S ≠ 0) (p : Protocol f (initial X Y S) 0) :
    D f ≤ 2 := by
  have h := rank_bound S hs p
  obtain ⟨g, hg, he⟩ :=
    LogRank.PowersPeel.direct bit bit_injective f Finset.univ Finset.univ
  have e : g = f := funext fun x => funext fun y =>
    he x (Finset.mem_univ x) y (Finset.mem_univ y)
  rw [e, LogRank.PowersPeel.rk, LogRank.Fractional.rankOn_univ] at hg
  exact (optimal.mp hg).trans (Nat.add_le_add_right (by simpa only [bit, Nat.mul_zero, pow_zero]
    using h) 1)

/-- Both deterministic bounds of Corollary 24.2. The constants work for
all finite dimensions, all exact protocols and all shared pure states. -/
theorem deterministic :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ c < 1 ∧
    ∀ {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      (f : X → Y → Bool) (S : Matrix A B ℂ), S ≠ 0 →
      ∀ q : ℕ, Protocol f (initial X Y S) q →
        (1 ≤ q → (D f : ℝ) ≤ exp (K * (q : ℝ)^(1-c))) ∧
        (D f : ℝ) ≤ (2 : ℝ) ^ exp (K * (q : ℝ)^(1-c)) := by
  obtain ⟨C, c, hC, hc, hc1, h⟩ := LogRank.tangent_bound
  let K := C * (3 * Real.log 2)^(1-c)
  have hL : 0 < 3 * log 2 := mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨K, c, mul_pos hC (Real.rpow_pos_of_pos hL _), hc, hc1, ?_⟩
  intro X Y A B _ _ _ _ f S hs q p
  have bound (hq : 1 ≤ q) : (D f : ℝ) ≤ exp (K * (q : ℝ)^(1-c)) := by
    let M := Matrix.of fun x y => bit (f x y)
    have hr : M.rank ≤ 2^(2*q) := rank_bound S hs p
    obtain ⟨n, hp, hn⟩ := (h bit bit_injective f).1
    refine (Nat.cast_le.mpr (optimal.mp hp)).trans (hn.trans ?_)
    apply Real.exp_le_exp.mpr
    change C * log (2 + (M.rank : ℝ)) ^ (1-c) ≤ _
    have hz : 0 ≤ log (2 + (M.rank : ℝ)) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) M.rank])
    have hpow := Real.rpow_le_rpow hz (rank_cost M.rank q hq hr) (sub_nonneg.mpr hc1.le)
    rw [Real.mul_rpow hL.le (Nat.cast_nonneg q)] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (mul_assoc C _ _).symm
  refine ⟨bound, ?_⟩
  by_cases hq : 1 ≤ q
  · have hD : (D f : ℝ) ≤ (2 : ℝ)^(D f) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := D f)).le
    rw [← Real.rpow_natCast] at hD
    exact hD.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (bound hq))
  · have : q = 0 := by omega
    subst q
    rw [Nat.cast_zero, Real.zero_rpow (sub_pos.mpr hc1).ne', mul_zero, Real.exp_zero, Real.rpow_one]
    exact_mod_cast at_zero S hs p

/- A check of the model. If Alice's input itself is one bit she can send
it and Bob can then read any Boolean function of their two inputs. -/
theorem one_bit_input (g : Bool → Y → Bool) :
    Protocol g (initial Bool Y (1 : Matrix Unit Unit ℂ)) 1 := by
  let W := initial Bool Y (1 : Matrix Unit Unit ℂ)
  let L : Matrix (Bool × Unit × Bool) (Bool × Unit) ℂ :=
    Matrix.of fun i j => if i.1 = j.1 ∧ i.2.2 = j.1 then 1 else 0
  have hl : localMap L := by
    intro i j hi
    simp [L, hi]
  let T := send (L * W)
  let P := diagonal fun j : Y × Bool × Unit => if g j.2.1 j.1 then (1 : ℂ) else 0
  have hp : localMap P := by
    intro i j hij
    exact diagonal_apply_ne _ (fun e => hij (congrArg Prod.fst e))
  have entry (i : Bool × Unit) (j : Y × Bool × Unit) :
      T i j = if j.2.1 = i.1 then 1 else 0 := by
    simp only [T, send, of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    cases i.1 <;> cases j.2.1 <;> simp [L, W, initial]
  refine Protocol.alice W L hl ?_ (Protocol.toBob (L * W) (.readB T P hp ?_))
  · ext ⟨x, u⟩ ⟨x', v⟩
    cases x <;> cases x' <;>
      simp [Matrix.mul_apply, L, Fintype.sum_prod_type]
  ext i j
  by_cases e : j.2.1 = i.1 <;> simp [P, mask, mul_diagonal, entry, e]

#print axioms one_bit_input
#print axioms rank_bound
#print axioms at_zero
#print axioms deterministic
end ExactCommunication
