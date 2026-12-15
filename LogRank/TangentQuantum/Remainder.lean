module
public import LogRank.TangentQuantum.TwoSlots

/-! The centered product remainder as the image of two perpendicular slots. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {p : Signal μ P} {b : ℝ} {f : X → Y → ℝ} {g : X → Z → ℝ}

lemma center_name (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) {x : X} (hx : 0 < μ x) (hfx : vnorm (f x) ≤ 1) :
    ∃ A : Matrix Y P ℝ, Op A (2*b) ∧ ∀ y, 0 < μ y → A *ᵥ perp p x y = f y - f x := by
  obtain ⟨A0,ha,h₀⟩ := h0
  obtain ⟨F,hf,hF⟩ := hf
  let c : Unit → ℝ := fun _ => 1
  let C := vecMulVec (f x) c
  have hc : Op C 1 := by
    have hu : vnorm c ≤ 1 := by simp [c,vnorm,dotProduct]
    simpa only [mul_one] using Op.outer hfx hu
  let A := F - C*A0
  have ht (y : X) (hy : 0 < μ y) : A *ᵥ p.v y = f y - f x := by
    rw [show A = F - C*A0 from rfl,sub_mulVec, ← mulVec_mulVec,← h₀ _ hy,← hF _ hy]
    simp [C,c,outer_apply,dotProduct]
  refine ⟨A,?_,fun y hy => ?_⟩
  · rw [two_mul]
    exact hf.sub (hc.on_left ha)
  · rw [perp,mulVec_sub,Matrix.mulVec_smul,ht _ hy,ht _ hx,sub_self,smul_zero,sub_zero]

def centered (W : Matrix (X × U) X ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ)
    (x : X) (a : U) : Y × Z → ℝ :=
  ∑ y, W (x,a) y • prodVec (f y - f x) (g y - g x)

def constantTerm (W : Matrix (X × U) X ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ)
    (x : X) (i : U × Y × Z) : ℝ :=
  action W (fun _ (_ : Unit) => 1) x (i.1,()) * (f x i.2.1 * g x i.2.2)

omit [Fintype U] [Fintype Y] [Fintype Z] in
lemma leibniz_formula (W : Matrix (X × U) X ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ) :
    leibniz W f g =
      fun x => (fun i => centered W f g x i.1 i.2) - constantTerm W f g x := by
  ext x i
  simp only [leibniz,constantTerm,centered,action,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,prodVec,Finset.sum_mul,Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma constantTerm_bound (W : Matrix (X × U) X ℝ) (hf : Bdd μ f 1) (hg : Bdd μ g 1) :
    rms μ (constantTerm W f g) ≤ rms μ (action W (fun _ (_ : Unit) => 1)) := by
  apply Real.sqrt_le_sqrt
  refine μ.E_mono fun x hx => ?_
  let c := action W (fun _ (_ : Unit) => 1) x
  have h : vnorm (fun i => c (i,())) ^2 = vnorm c ^2 := by
    simp [vnorm_sq,dotProduct,Fintype.sum_prod_type]
  rw [← h]
  change vnorm (prodVec (fun i => c (i,())) (prodVec (f x) (g x))) ^2 ≤ _
  rw [vnorm_prod]
  refine pow_le_pow_left₀ (mul_nonneg (vnorm_nn _) (vnorm_nn _)) (mul_le_of_le_one_right (vnorm_nn _) ?_) _
  simpa only [one_mul] using pair_bdd hf hg x hx

abbrev modelData (p : Signal μ P) (m : ℕ) (d M : ℝ) :=
  Bands (extra p (p.copies m)) (p.copies m) d M

variable {m : ℕ} {d M : ℝ} (B : modelData p m d M)

lemma centered_bound (u : Signal μ U) (hm : 1 ≤ m) (hd : 0 < d)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) (hg : Named μ p.v g b) {x : X} (hx : 0 < μ x)
    (hfx : vnorm (f x) ≤ 1) (hgx : vnorm (g x) ≤ 1) (a : U) :
    vnorm (centered (B.operator u) f g x a) ≤
    1000 * √d * ((2*b)*(2*b)) * (2/m) * vnorm (B.emit u x a) := by
  let v y := μ y * B.kernel u a x y
  obtain ⟨F,hF,eF⟩ := center_name h0 hf hx hfx
  obtain ⟨G,hG,eG⟩ := center_name h0 hg hx hgx
  have h₁ : centered (B.operator u) f g x a =
      (1000 * √d) • ((F ⊗ₖ G) *ᵥ ∑ y, v y • secondSlot p m x y) := by
    rw [centered, Matrix.mulVec_sum, Finset.smul_sum]
    refine sum_congr rfl fun y _ => ?_
    rcases (μ.nn y).eq_or_lt with hy|hy
    · simp [v,← hy,B.support u x a y hy.symm]
    · rw [Matrix.mulVec_smul,secondSlot, Matrix.mulVec_smul,kron_prodVec,eF _ hy,eG _ hy,
        smul_smul,smul_smul]
      simp only [Bands.operator,v,Matrix.of_apply,mul_assoc]
  have h₂ : ∑ y, v y • (extra p (p.copies m)).v y = B.emit u x a := by
    ext i
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Bands.emit,Law.E,mul_assoc]
  rw [h₁,vnorm_scale,abs_of_nonneg (by positivity)]
  have he := slot_bound p hm hx v
  rw [h₂] at he
  refine (mul_le_mul_of_nonneg_left ((hF.kron hG).eval he) (by positivity : 0 ≤ 1000 * √d)).trans_eq ?_
  ring

end LogRank.TangentQuantum
