module

public import LogRank.ScaleTransfer.Penalties

/-!
# A recursive filter for repeated tests

At each stage either stop, or spend one group of b factors on any
one test at a cost of two per factor. Each such choice contributes
the square of its reciprocal to the next Gram form.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {b : ℕ}

def nextTests (L : Gauge (Fin b → H)) {n : ℕ} (B : Mat (Fin n → H)) :
    Gauge (Fin (b+n) → H) where
  J := L.J
  E j := L.E j × (Fin n → H)
  B j := ((2:ℝ)^b)⁻¹ • ((L.B j ⊗ₖ B) * splitM H b n)

lemma next_apply (L : Gauge (Fin b → H)) {n : ℕ} (B : Mat (Fin n → H))
    (j : L.J) (v : H → ℂ) :
    opC ((nextTests L B).B j) (pw (b+n) v) =
      ((((2:ℝ)^b)⁻¹:ℝ):ℂ) • pair (opC (L.B j) (pw b v)) (opC B (pw n v)) := by
  change opC (((2:ℝ)^b)⁻¹ • ((L.B j ⊗ₖ B) * splitM H b n)) (pw (b+n) v) = _
  rw [opC_scale,opC_mul,opC_split,opC_kron]

def nextRoot (L : Gauge (Fin b → H)) {n : ℕ} (B : Mat (Fin n → H))
    (k : ℕ) (e : b+n = k) : Mat (Fin k → H) :=
  e ▸ penaltyRoot (nextTests L B)

def blockRoot (L : Gauge (Fin b → H)) (k : ℕ) : Mat (Fin k → H) :=
  if h : 0 < b ∧ b ≤ k then
    nextRoot L (blockRoot L (k-b)) k (Nat.add_sub_of_le h.2)
  else 1
termination_by k
decreasing_by omega

lemma block_step (L : Gauge (Fin b → H)) (hb : 0 < b) (n : ℕ) :
    blockRoot L (b+n) = penaltyRoot (nextTests L (blockRoot L n)) := by
  have he : ∀ m (e : b+m = b+n), nextRoot L (blockRoot L m) (b+n) e =
      penaltyRoot (nextTests L (blockRoot L n)) := by
    intro m e
    have hmn : m = n := by omega
    subst m
    rfl
  rw [blockRoot,dite_eq_left ⟨hb,Nat.le_add_right _ _⟩]
  exact he _ _

lemma block_dom (L : Gauge (Fin b → H)) (k : ℕ) :
    Dom 1 ((blockRoot L k)ᵀ * blockRoot L k) := by
  by_cases h : 0 < b ∧ b ≤ k
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.2
    rw [block_step L h.1]
    exact penalty_dom _
  rw [blockRoot,dite_eq_right h,transpose_one,one_mul]
  exact fun _ => le_rfl

def filtered (L : Gauge (Fin b → H)) (k : ℕ) (v : H → ℂ) :=
  opC (blockRoot L k) (pw k v)

lemma block_free (L : Gauge (Fin b → H)) (k : ℕ) : Reads (filtered L k) (pw k) 1 1 :=
  Reads.identity_of_dom _ (block_dom L k)

lemma block_energy (L : Gauge (Fin b → H)) (hb : 0 < b) (n : ℕ) (v : H → ℂ) :
    cnorm (filtered L (b+n) v)^2 = (cnorm v ^ (b+n)) ^ 2 +
      ∑ j : L.J, ((2^b:ℝ)⁻¹ * (cnorm (opC (L.B j) (pw b v)) * cnorm (filtered L n v)))^2 := by
  rw [filtered,block_step L hb,penalty_complex,cnorm_pw]
  congr 1
  change (∑ j : L.J, _) = _
  refine sum_congr rfl fun j _ => ?_
  rw [next_apply]
  change cnorm (((((2:ℝ)^b)⁻¹:ℝ):ℂ) • pair (opC (L.B j) (pw b v)) (filtered L n v))^2 = _
  rw [cnorm_real_smul,cnorm_pair,abs_of_pos (by positivity)]


lemma block_entry {s u : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (hu : u^2 ≤ 1+1/256) (b : ℕ) :
    ((2^b:ℝ)⁻¹ * (s*u))^2 ≤ 2 / 4^b := by
  rw [mul_pow,inv_pow,mul_pow,pow_right_comm,inv_mul_eq_div]
  norm_num
  have he := pow_le_pow_left₀ hs hs' 2
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (sq_nonneg u) (by simpa using he)).trans (by linarith only [hu]))
    (by positivity)

theorem block_small (L : Gauge (Fin b → H)) (hb : 0 < b)
    (hcard : (Fintype.card L.J:ℝ)*512 ≤ 4^b) {v : H → ℂ} (hv : cnorm v ≤ 1)
    (hl : ∀ j, cnorm (opC (L.B j) (pw b v)) ≤ 1) (k : ℕ) :
    cnorm (filtered L k v)^2 ≤ 1 + 1/256 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hbase : (cnorm v ^ k)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (pow_nonneg (cnorm_nn _) k)
        (pow_le_one₀ (cnorm_nn _) hv) 2
    by_cases h : b ≤ k
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [block_energy L hb]
      refine add_le_add hbase ?_
      have hn := ih n (by omega)
      refine le_trans (sum_le_sum (g := fun _ => 2 / (4:ℝ)^b)
        (fun j _ => block_entry (cnorm_nn _) (hl j) hn _)) ?_
      rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith only [hcard]
    rw [filtered,blockRoot,dite_eq_right (show ¬(0 < b ∧ b ≤ k) from fun e => h e.2),
      opC_one,cnorm_pw]
    linarith only [hbase]

/-- A single test represents the repeated atom with a bounded preimage. -/
def BlockAtom (L : Gauge (Fin b → H)) (d : H → ℂ) (r : ℝ) : Prop :=
  ∃ j : L.J, ∃ u : L.E j → ℂ, cnorm u ≤ r ∧
    ∀ v : H → ℂ, opC (L.B j) (pw b v) ⬝ᵥ u = (v ⬝ᵥ d)^b

lemma read_next (L : Gauge (Fin b → H)) (hb : 0 < b) (j : L.J) (n : ℕ) :
    Reads (filtered L (b+n))
      (fun v => pair (opC (L.B j) (pw b v)) (filtered L n v)) 1 (2^b) := by
  have h := Reads.of_dom (V := L.E j × (Fin n → H)) (pw (b+n) (H := H)) (penalty_dom_test (nextTests L (blockRoot L n)) j)
  intro z
  obtain ⟨y,hy,he⟩ := h z
  rw [one_mul] at hy
  refine ⟨((2^b:ℝ):ℂ) • y,?_,?_⟩
  · rw [cnorm_real_smul,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  intro v
  rw [filtered,block_step L hb,dotProduct_smul,smul_eq_mul,he]
  simp only [Pi.one_apply,one_mul]
  change ((2^b:ℝ):ℂ) *
    (opC (((2:ℝ)^b)⁻¹ • ((L.B j ⊗ₖ blockRoot L n) * splitM H b n)) (pw (b+n) v) ⬝ᵥ z) = _
  rw [opC_scale,opC_mul,opC_split,opC_kron,smul_dotProduct,smul_eq_mul,
    Complex.ofReal_inv,mul_inv_cancel_left₀ (by positivity)]
  rfl

lemma BlockAtom.read {L : Gauge (Fin b → H)} {d : H → ℂ} {r : ℝ}
    (h : BlockAtom L d r) (hb : 0 < b) (n : ℕ) :
    Reads (filtered L (b+n)) (filtered L n) (fun v => (v ⬝ᵥ d)^b) (2^b * r) := by
  obtain ⟨j,u,hu,he⟩ := h
  have hh := (read_next L hb j n).comp (by positivity)
    (Reads.consume (fun v => opC (L.B j) (pw b v)) (filtered L n) u)
  exact (hh.mono (mul_le_mul_of_nonneg_left hu (by positivity))).congr
    fun v => by rw [Pi.one_apply,one_mul,he]

end LogRank.ScaleTransfer.Coord
