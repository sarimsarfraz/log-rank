module
public import LogRank.ScaleModel.Taylor

/-! Operator bounds for matrix-valued homogeneous expressions. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V J : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  [Fintype J] {p q n : ℕ} {R D : ℝ}

omit [Fintype Z] in
lemma atPower_transform (A : Coeff p U H Z) (B : Matrix U V ℝ) (C : Matrix H J ℝ)
    (v : V → ℝ) :
    atPower (A * (tensorMap (fun _ : Fin p => B) ⊗ₖ C)) v = atPower A (B *ᵥ v) * C := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, atPower, slice_apply, ← mulVec_mulVec, kron_prodVec, power_map,
    ← mulVec_mulVec, slice_apply]

omit [Fintype Z] in
lemma atPower_input (A : Coeff p U H Z) (B : Matrix H J ℝ) (v : U → ℝ) :
    atPower (A * ((1 : Mat (Word U p)) ⊗ₖ B)) v = atPower A v * B :=
  by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [atPower, atPower, slice_apply, ← mulVec_mulVec, kron_prodVec, one_mulVec,
    ← mulVec_mulVec, slice_apply]

omit [Fintype V] in
lemma atPower_output (B : Matrix V H ℝ) (A : Coeff p U Z H) (u : U → ℝ) :
    atPower (B*A) u = B * atPower A u := by
  simp only [atPower, slice, Matrix.mul_assoc]

/-- A homogeneous expression with a Hilbert tensor coefficient of controlled norm. -/
def Rep (p : ℕ) (f : (U → ℝ) → Matrix Z H ℝ) (R : ℝ) : Prop :=
  ∃ A : Coeff p U H Z, Op A R ∧ ∀ v, atPower A v = f v

lemma Op.rep {A : Coeff p U H Z} (h : Op A R) : Rep p (ScaleModel.atPower A) R := ⟨A,h,fun _ => rfl⟩

lemma Op.rep_const {A : Matrix Z H ℝ} (h : Op A R) (U : Type) [Fintype U] :
    Rep 0 (fun _ : U → ℝ => A) R := by
  let e : H → Word U 0 × H := fun i => (Fin.elim0, i)
  refine ⟨A * (ScaleAlgebra.push e)ᵀ, h.on_right (Op.push (f := e)
    (fun _ _ h => congrArg Prod.snd h)).transpose, ?_⟩
  intro v
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [ScaleModel.atPower, slice_apply, ← mulVec_mulVec]
  congr 1
  ext j
  simp [push_tr_apply, e, prodVec, power_apply]

lemma Op.tensorPow {A : Matrix V U ℝ} (h : Op A R) (p : ℕ) :
    Op (tensorMap (fun _ : Fin p => A)) (R^p) := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    Op.product (I := Fin p) (A := fun _ => A) (a := fun _ => R) (fun _ => h)

lemma Op.composePower {A : Coeff p U H Z} {B : Coeff q U J H}
    (h : Op A R) (g : Op B D) (eq : p+q=n) :
    Op (ScaleModel.pack (A * ((1 : Mat (Word U p)) ⊗ₖ B)) eq) (R*D) := by
  simpa only [one_mul] using (h.comp ((Op.one _).kron g)).pack eq

namespace Rep
variable {f g : (U → ℝ) → Matrix Z H ℝ}

lemma nn (h : Rep p f R) : 0 ≤ R := by
  obtain ⟨_, ha, _⟩ := h
  exact ha.nn

lemma mono (h : Rep p f R) (hd : R ≤ D) : Rep p f D := by
  obtain ⟨A, ha, hA⟩ := h
  exact ⟨A, ha.mono hd, hA⟩

lemma congr (h : Rep p f R) (hg : ∀ v, f v = g v) : Rep p g R :=
  funext hg ▸ h

lemma zero (p : ℕ) : Rep p (fun _ : U → ℝ => (0 : Matrix Z H ℝ)) 0 :=
  ⟨0, Op.zero _ _, by simp [atPower, slice]⟩

lemma smul (h : Rep p f R) (a : ℝ) : Rep p (fun v => a • f v) (|a| * R) := by
  obtain ⟨A, ha, hA⟩ := h
  exact ⟨a • A, ha.smul _, fun v => by rw [atPower_coef_smul, hA]⟩

lemma scale (h : Rep p f R) {a : ℝ} (ha : 0 ≤ a) : Rep p (fun v => a • f v) (a*R) := by
  simpa only [abs_of_nonneg ha] using h.smul a

lemma add (h : Rep p f R) (j : Rep p g D) : Rep p (fun v => f v + g v) (R+D) := by
  obtain ⟨A, ha, hA⟩ := h
  obtain ⟨B, hb, hB⟩ := j
  exact ⟨A+B, ha.add hb, fun v => by rw [atPower_add, hA, hB]⟩

lemma output (h : Rep p f R) {A : Matrix V Z ℝ} (ha : Op A D) :
    Rep p (fun v => A * f v) (D*R) := by
  obtain ⟨B, hb, hB⟩ := h
  exact ⟨A*B, ha.comp hb, fun v => by rw [atPower_output, hB]⟩

lemma input (h : Rep p f R) {B : Matrix H J ℝ} (hb : Op B D) :
    Rep p (fun v => f v * B) (R*D) := by
  obtain ⟨A, ha, hA⟩ := h
  refine ⟨A * ((1 : Mat (Word U p)) ⊗ₖ B), ?_, fun v => by rw [atPower_input, hA]⟩
  simpa only [one_mul] using ha.comp ((Op.one _).kron hb)

lemma pre (h : Rep p f R) {B : Matrix U V ℝ} (hb : Op B D) :
    Rep p (fun v => f (B *ᵥ v)) (R*D^p) := by
  obtain ⟨A, ha, hA⟩ := h
  refine ⟨A * (tensorMap (fun _ : Fin p => B) ⊗ₖ (1 : Mat H)), ?_,
    fun v => by rw [atPower_transform, hA, Matrix.mul_one]⟩
  simpa only [mul_one] using ha.comp ((hb.tensorPow p).kron (Op.one _))

lemma mul (h : Rep p f R) {g : (U → ℝ) → Matrix H J ℝ} (j : Rep q g D) (eq : p+q=n) :
    Rep n (fun v => f v * g v) (R*D) := by
  obtain ⟨A, ha, hA⟩ := h
  obtain ⟨B, hb, hB⟩ := j
  refine ⟨_, ha.composePower hb eq, fun v => ?_⟩
  rw [pack_power, atPower_input, atPower_output, hA, hB]

lemma sum {I : Type} {s : Finset I} {F : I → (U → ℝ) → Matrix Z H ℝ} {r : I → ℝ}
    (h : ∀ i ∈ s, Rep p (F i) (r i)) :
    Rep p (fun v => ∑ i ∈ s, F i v) (∑ i ∈ s, r i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (U := U) (Z := Z) (H := H) p)
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma sum_bound {I : Type} {s : Finset I} {F : I → (U → ℝ) → Matrix Z H ℝ}
    (h : ∀ i ∈ s, Rep p (F i) R) :
    Rep p (fun v => ∑ i ∈ s, F i v) (s.card*R) := by
  simpa only [sum_const, nsmul_eq_mul] using Rep.sum (r := fun _ => R) h

lemma canonical {A : Coeff p U H Z} (h : Rep p (atPower A) R) :
    Op (ScaleModel.canonical A) R := by
  obtain ⟨B, hb, hB⟩ := h
  rw [← canonical_ext hB]
  exact hb.canonical

end Rep
end LogRank.ScaleModel
