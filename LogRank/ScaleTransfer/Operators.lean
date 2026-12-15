module

public import LogRank.ScaleTransfer.Expansion

/-!
# Real operators and complex tests

A domination of real Gram forms gives a readout on complex coordinates
by taking the complexification of the real contractive factor.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H G U V X : Type} [Fintype H] [Fintype G] [Fintype U] [Fintype V]

def opC (A : Matrix G H ℝ) (v : H → ℂ) := A.map Complex.ofReal *ᵥ v

omit [Fintype G] in
lemma opC_lift (A : Matrix G H ℝ) (v : H → ℝ) :
    opC A (lift v) = lift (A *ᵥ v) := mul_lift _ _

omit [Fintype U] in
lemma opC_mul (A : Matrix U G ℝ) (B : Matrix G H ℝ) (v : H → ℂ) :
    opC (A * B) v = opC A (opC B v) := by
  have h : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [opC,h,← mulVec_mulVec]
  rfl

lemma opC_one [DecidableEq H] (v : H → ℂ) : opC (1 : Mat H) v = v := by
  rw [opC,Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one,one_mulVec]

omit [Fintype G] in
lemma opC_smul (A : Matrix G H ℝ) (s : ℂ) (v : H → ℂ) :
    opC A (s • v) = s • opC A v := mulVec_smul _ _ _

omit [Fintype G] in
lemma opC_scale (s : ℝ) (A : Matrix G H ℝ) (v : H → ℂ) :
    opC (s • A) v = (s:ℂ) • opC A v := by
  have eq : (s • A).map Complex.ofReal = (s:ℂ) • A.map Complex.ofReal := by
    ext
    simp [Complex.ofReal_mul]
  rw [opC,eq,smul_mulVec]
  rfl

lemma opC_dot (A : Matrix G H ℝ) (v : H → ℂ) (w : G → ℂ) :
    opC A v ⬝ᵥ w = v ⬝ᵥ opC Aᵀ w := (dot_adj A w v).symm

omit [Fintype G] [Fintype V] in
lemma opC_kron (A : Matrix G H ℝ) (B : Matrix V U ℝ) (v : H → ℂ) (u : U → ℂ) :
    opC (A ⊗ₖ B) (pair v u) = pair (opC A v) (opC B u) := by
  funext a
  simp only [opC,pair,mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.map_apply,kroneckerMap_apply,Complex.ofReal_mul,sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype G] in
lemma opC_mix [Fintype X] (A : Matrix G H ℝ) (c : X → ℂ) (v : X → H → ℂ) :
    opC A (mix c v) = mix c (fun i => opC A (v i)) := by
  simp only [opC,mix,mulVec_sum,mulVec_smul]

lemma small_c {A : Matrix G H ℝ} (h : Small A) (v : H → ℂ) : cnorm (opC A v) ≤ cnorm v := by
  have ha : Bound A 1 := fun u => by rw [one_mul]; exact sqrt_le_sqrt (h u)
  exact (boundC ha zero_le_one v).trans_eq (one_mul _)

lemma Reads.of_dom [DecidableEq H] (v : X → H → ℂ)
    {A : Matrix U H ℝ} {B : Matrix V H ℝ} (h : Dom (Bᵀ * B) (Aᵀ * A)) :
    Reads (fun x => opC A (v x)) (fun x => opC B (v x)) 1 1 := by
  have he : Dom (Bᵀ * Bᵀᵀ) (Aᵀ * Aᵀᵀ) := by simp only [transpose_transpose,h]
  obtain ⟨hX,hx⟩ := factor he
  intro z
  refine ⟨opC (back Aᵀ * Bᵀ) z,(small_c hx _).trans_eq (one_mul _).symm,?_⟩
  intro x
  rw [opC_dot,← opC_mul,hX,Pi.one_apply,one_mul,opC_dot]

def powR (n : ℕ) (v : H → ℝ) : (Fin n → H) → ℝ := fun a => ∏ i, v (a i)

omit [Fintype H] in
lemma lift_pow (n : ℕ) (v : H → ℝ) : lift (powR n v) = pw n (lift v) := by
  funext a
  simp only [lift,powR,pw,Complex.ofReal_prod]

omit [Fintype H] [Fintype G] in
lemma lift_pair (v : H → ℝ) (u : G → ℝ) : lift (prodVec v u) = pair (lift v) (lift u) := by
  funext a
  simp only [lift,prodVec,pair,Complex.ofReal_mul]

lemma vnorm_pow (n : ℕ) (v : H → ℝ) : vnorm (powR n v) = vnorm v ^ n := by
  rw [← cnorm_lift,lift_pow,cnorm_pw,cnorm_lift]

lemma dot_pow (n : ℕ) (v u : H → ℝ) : powR n v ⬝ᵥ powR n u = (v ⬝ᵥ u)^n := by
  apply Complex.ofReal_injective
  rw [← dot_lift,lift_pow,lift_pow,dot_pw,dot_lift,Complex.ofReal_pow]


/-- A linear operation on each copy. -/
def powM (n : ℕ) (A : Matrix U H ℝ) : Matrix (Fin n → U) (Fin n → H) ℝ :=
  Matrix.of fun a b => ∏ i, A (a i) (b i)

omit [Fintype U] in
lemma opC_powM (n : ℕ) (A : Matrix U H ℝ) (v : H → ℂ) :
    opC (powM n A) (pw n v) = pw n (opC A v) := by
  funext a
  simp only [powM,opC,pw,mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    Complex.ofReal_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => (A (a i) b:ℂ) * v b).symm

omit [Fintype U] in
lemma powM_mul (n : ℕ) (A : Matrix U H ℝ) (v : H → ℝ) :
    powM n A *ᵥ powR n v = powR n (A *ᵥ v) := by
  funext a
  simp only [powM,powR,mulVec,dotProduct,Matrix.of_apply,← prod_mul_distrib]
  exact (Fintype.prod_sum fun i b => A (a i) b * v b).symm

/-- Read each coordinate indexed by a specified function. -/
def pullM (e : G → H) : Matrix G H ℝ := Matrix.of fun i j => if e i = j then 1 else 0

omit [Fintype G] in
lemma opC_pull (e : G → H) (v : H → ℂ) : opC (pullM e) v = v ∘ e := by
  funext a
  simp [pullM,opC,mulVec,dotProduct,apply_ite Complex.ofReal,ite_mul]

omit [Fintype G] in
lemma pullM_mul (e : G → H) (v : H → ℝ) : pullM e *ᵥ v = v ∘ e := by
  funext a
  simp [pullM,mulVec,dotProduct,ite_mul]

def splitM (H : Type) (m n : ℕ) : Matrix ((Fin m → H) × (Fin n → H)) (Fin (m+n) → H) ℝ :=
  pullM (Fin.appendEquiv m n)

lemma opC_split (m n : ℕ) (v : H → ℂ) :
    opC (splitM H m n) (pw (m+n) v) = pair (pw m v) (pw n v) := by
  rw [splitM,opC_pull]
  exact funext (pw_append _)

lemma splitM_mul (m n : ℕ) (v : H → ℝ) :
    splitM H m n *ᵥ powR (m+n) v = prodVec (powR m v) (powR n v) := by
  rw [splitM,pullM_mul]
  funext a
  change (∏ i, v (Fin.append a.1 a.2 i)) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,powR,prodVec]

end LogRank.ScaleTransfer.Coord
