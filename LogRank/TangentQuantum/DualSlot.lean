module
public import LogRank.TangentQuantum.Difference
public import LogRank.TangentQuantum.Insertion

/-! A perpendicular slot computes the commutation defect without an inverse Gram factor. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {p : Signal μ P} {m : ℕ} {a : X → V → ℝ} {h : X → Y → ℝ} {b L : ℝ}
  {D : Matrix Y (V × Z) ℝ}

def leftSlots (p : Signal μ P) (m : ℕ) (w : X → E → ℝ) (x : X) :=
  prodVec (prodVec (w x) ((p.copies m).v x)) (p.v x)

def rightSlots (p : Signal μ P) (m : ℕ) (D : Matrix Y (V × Z) ℝ)
    (A : X → Matrix V P ℝ) (h : X → Y → ℝ) (y : X) :=
  prodVec (insertMean m (p.v y) ((differenceTest D (A y))ᵀ *ᵥ h y)) (p.v y)

lemma leftSlots_rms (p : Signal μ P) (m : ℕ) (w : X → E → ℝ) :
    rms μ (leftSlots p m w) = rms μ w := by
  unfold leftSlots
  rw [joint_rms,joint_rms]

lemma rightSlots_rms (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hd : Op D L) (hh : Bdd μ h 1) {A : X → Matrix V P ℝ}
    (hA : ∀ y, 0 < μ y → Op (A y) (2*b))
    (hperp : ∀ y, 0 < μ y → A y *ᵥ p.v y = 0) :
    rms μ (rightSlots p m D A h) ≤ L * (2*b) / √(m : ℝ) := by
  have hl := hd.nn
  unfold rightSlots
  rw [joint_rms]
  refine rms_le (by positivity) ?_
  intro y hy
  rw [insertMean_norm hm (p.unit y hy) (differenceTest_perp D (hperp _ hy) _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [mul_one] using (differenceTest_op hd (hA _ hy)).transpose.eval (hh _ hy)

def extendTest (P : Type) [Fintype P] (m : ℕ) (F : X → Matrix Z E ℝ) (z : X) :=
  (F z ⊗ₖ (1 : Mat (Fin m → P))) ⊗ₖ (1 : Mat P)

omit [Fintype X] in
lemma extendTest_op (P : Type) [Fintype P] (m : ℕ) {F : X → Matrix Z E ℝ} {z : X}
    {G : ℝ} (hf : Op (F z) G) : Op (extendTest P m F z) G := by
  simpa only [extendTest,mul_one] using (hf.kron (Op.one (Fin m → P))).kron (Op.one P)

omit [Fintype Z] in
lemma extendTest_apply (p : Signal μ P) (m : ℕ) (F : X → Matrix Z E ℝ)
    (w : X → E → ℝ) (z x : X) :
    extendTest P m F z *ᵥ leftSlots p m w x =
      prodVec (prodVec (F z *ᵥ w x) ((p.copies m).v x)) (p.v x) := by
  rw [extendTest,leftSlots,kron_prodVec,kron_prodVec,one_mulVec,one_mulVec]

lemma slot_pair (hm : 1 ≤ m) (D : Matrix Y (V × Z) ℝ)
    (F : X → Matrix Z E ℝ) (w : X → E → ℝ)
    (h : X → Y → ℝ) {A : X → Matrix V P ℝ}
    {x y : X} (ha : A y *ᵥ p.v x = a y - a x) (z : X) :
    (extendTest P m F z *ᵥ leftSlots p m w x) ⬝ᵥ rightSlots p m D A h y =
      ((p.copies m).v x ⬝ᵥ (p.copies m).v y) *
        ((F z *ᵥ w x) ⬝ᵥ adjointField D a h y -
          (timesTest D F z *ᵥ prodVec (a x) (w x)) ⬝ᵥ h y) := by
  rw [extendTest_apply,rightSlots,timesTest_apply,← differencePair D a h x y _ ha]
  exact insertMean_dot hm _ _ _ _

end LogRank.TangentQuantum
