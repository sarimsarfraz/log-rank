module
public import LogRank.TangentQuantum.DualSlot
public import LogRank.TangentQuantum.Remainder

/-! Dual estimate when the test has a pointwise operator bound. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {p : Signal μ P} {m : ℕ} {a : X → V → ℝ} {h : X → Y → ℝ}
  {d M b G L : ℝ} {D : Matrix Y (V × Z) ℝ} (B : modelData p m d M)

def discrepancy (F : X → Matrix Z E ℝ) (w : X → E → ℝ)
    (D : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ) :=
  B.weighted F w (adjointField D a h) -
    B.weighted (timesTest D F) (fun x => prodVec (a x) (w x)) h

lemma discrepancy_eq (hm : 1 ≤ m) (F : X → Matrix Z E ℝ) (w : X → E → ℝ)
    (D : Matrix Y (V × Z) ℝ) (h : X → Y → ℝ) {A : X → Matrix V P ℝ}
    (ha : ∀ y x, 0 < μ x → A y *ᵥ p.v x = a y - a x) :
    discrepancy B F w D a h =
      B.form (extendTest P m F) (leftSlots p m w) (rightSlots p m D A h) := by
  rw [discrepancy,Bands.weighted,Bands.weighted,← B.integral_sub,B.form_integral]
  apply B.integral_congr
  intro z x y _ hx _
  rw [slot_pair hm D F w h (ha _ _ hx) z,mul_sub]

lemma good_discrepancy (hm : 1 ≤ m) (hb : 1 ≤ b) (hG : 0 ≤ G)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1) (hh : Bdd μ h 1)
    (hd : Op D L) {F : X → Matrix Z E ℝ} (hf : ∀ z, Op (F z) G) (w : X → E → ℝ) :
    |discrepancy B F w D a h| ≤ G * rms μ w * (L * (2*b) / √(m:ℝ)) := by
  obtain ⟨A,hA,he⟩ := difference_name h0 ha hu
  rw [discrepancy_eq B hm F w D h he]
  refine (B.form_bound hG (fun z _ => extendTest_op P m (hf z)) _ _).trans ?_
  rw [leftSlots_rms]
  exact mul_le_mul_of_nonneg_left (rightSlots_rms hm hb hd hh hA
    fun y hy => (he y y hy).trans (sub_self _)) (mul_nonneg hG (rms_nn _ _))

end LogRank.TangentQuantum
