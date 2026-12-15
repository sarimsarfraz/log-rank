module
public import LogRank.ScaleModel.Split

/-! Taylor coefficients on a pure power, with the last input left free. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {U H Z V : Type} [Fintype U] [Fintype H] [Fintype Z] [Fintype V]
  {p q n : ℕ} {R : ℝ}

omit [Fintype Z] in
lemma atPower_coef_smul (A : Coeff p U H Z) (a : ℝ) (u : U → ℝ) :
    atPower (a • A) u = a • atPower A u := by
  rw [atPower, atPower, slice, slice, Matrix.smul_mul]

omit [Fintype Z] in
lemma atPower_add (A B : Coeff p U H Z) (u : U → ℝ) :
    atPower (A+B) u = atPower A u + atPower B u := by
  rw [atPower, atPower, atPower, slice, slice, slice, Matrix.add_mul]

omit [Fintype Z] in
lemma atPower_sum {I : Type} (s : Finset I) (A : I → Coeff p U H Z) (u : U → ℝ) :
    atPower (∑ i ∈ s, A i) u = ∑ i ∈ s, atPower (A i) u := by
  simp only [atPower, slice, Matrix.sum_mul]

omit [Fintype Z] in
lemma atPower_smul (A : Coeff p U H Z) (a : ℝ) (u : U → ℝ) :
    atPower A (a • u) = a^p • atPower A u := by
  rw [atPower, atPower, power_smul, slice_smul]

lemma Op.atPower {A : Coeff p U H Z} (h : Op A R) (u : U → ℝ) :
    Op (ScaleModel.atPower A u) (R * vnorm u ^ p) := by
  rw [← power_norm]
  exact h.slice _

omit [Fintype U] in
lemma pureTensor_perm (v : Fin p → U → ℝ) (σ : Equiv.Perm (Fin p)) (x : Word U p) :
    pureTensor (v ∘ σ) (x ∘ σ) = pureTensor v x :=
  Equiv.prod_comp σ (fun i => v i (x i))

omit [Fintype Z] in
lemma slice_perm (A : Coeff p U H Z) (v : Fin p → U → ℝ) (σ : Equiv.Perm (Fin p)) :
    slice (canonical A) (pureTensor (v ∘ σ)) = slice (canonical A) (pureTensor v) := by
  ext z j
  simp only [slice_entry, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl U)) _ _ fun x => ?_
  let y := x ∘ σ.symm
  have he : x = y ∘ σ := (funext fun i => by simp [y]).symm
  change _ = canonical A z (y,j) * pureTensor v y
  conv_lhs => rw [he]
  rw [canonical_perm, pureTensor_perm]

omit [Fintype U] in
lemma pureTensor_add (u v : Fin p → U → ℝ) :
    pureTensor (fun i => u i + v i) =
      ∑ s ∈ (univ : Finset (Fin p)).powerset, pureTensor (fun i => if i ∈ s then v i else u i) := by
  ext x
  simp only [pureTensor, Finset.sum_apply, Pi.add_apply]
  simp_rw [add_comm (u _ _)]
  rw [Finset.prod_add (fun i => v i (x i)) (fun i => u i (x i))]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => rw [← prod_sdiff (subset_univ s), mul_comm]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.mp hi).2]

omit [Fintype U] in
lemma append_subset (s : Finset (Fin (p+q))) (u v : U → ℝ) (hs : s.card=q) :
    ∃ σ : Equiv.Perm (Fin (p+q)),
      (fun i => if i ∈ s then v else u) ∘ σ =
      Fin.append (fun _ : Fin p => u) (fun _ : Fin q => v) := by
  apply perm_of_count
  intro f
  conv_rhs => rw [Fin.sum_univ_add]
  conv_lhs => rw [← sum_sdiff (subset_univ s)]
  rw [sum_congr rfl (fun i hi => congrArg f (ite_eq_right (mem_sdiff.mp hi).2)),
    sum_congr rfl (fun i hi => congrArg f (ite_eq_left hi))]
  simp [card_sdiff_of_subset (subset_univ s), hs]

/-- Partial derivative divided by the factorial, represented as a symmetric coefficient. -/
def jet (A : Coeff n U H Z) (u : U → ℝ) (p : ℕ) : Coeff p U H Z :=
  if hp : p ≤ n then
    (n.choose p : ℝ) • atPower (pop (canonical A) (Nat.sub_add_cancel hp)) u
  else 0


omit [Fintype Z] in
lemma jet_eq (A : Coeff n U H Z) (u : U → ℝ) (hp : p ≤ n) :
    jet A u p = (n.choose p : ℝ) • atPower (pop (canonical A) (Nat.sub_add_cancel hp)) u :=
  dite_eq_left hp

omit [Fintype Z] in
lemma canonical_jet (A : Coeff n U H Z) (u : U → ℝ) (p : ℕ) :
    canonical (jet A u p) = jet A u p := by
  by_cases hp : p ≤ n
  · rw [jet_eq A u hp, atPower, canonical, Matrix.smul_mul, ← canonical, canonical_slice]
  · simp [jet, hp, canonical]

lemma Op.jet {A : Coeff n U H Z} (h : Op A R) (u : U → ℝ) (hp : p ≤ n) :
    Op (ScaleModel.jet A u p) (n.choose p * (R * vnorm u ^ (n-p))) := by
  rw [jet_eq _ _ hp]
  exact ((h.canonical.pop _).atPower _).scale (by positivity)

omit [Fintype Z] in
lemma subset_power (A : Coeff n U H Z) (eq : p+q=n) (s : Finset (Fin n))
    (hs : s.card = q) (u v : U → ℝ) :
    slice (canonical A) (pureTensor (fun i => if i ∈ s then v else u)) =
      atPower (atPower (pop (canonical A) eq) u) v := by
  subst n
  obtain ⟨σ, hσ⟩ := append_subset s u v hs
  rw [← slice_perm _ _ σ, hσ, ← pop_append]
  rfl

omit [Fintype Z] in
lemma slice_sum {I : Type} (A : Matrix Z (U × H) ℝ) (s : Finset I) (v : I → U → ℝ) :
    slice A (∑ i ∈ s, v i) = ∑ i ∈ s, slice A (v i) := by
  ext z h
  simp only [slice_entry, dotProduct_sum, Matrix.sum_apply]

omit [Fintype Z] in
lemma atPower_taylor (A : Coeff n U H Z) (u v : U → ℝ) :
    atPower A (u+v) = ∑ p ∈ range (n+1), atPower (jet A u p) v := by
  rw [← canonical_power, atPower, power, pureTensor_add (fun _ => u) (fun _ => v), slice_sum,
    sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun p hp => ?_
  have hp' : p ≤ n := by simpa using hp
  rw [jet_eq A u hp', atPower_coef_smul]
  have hc : (powersetCard p (univ : Finset (Fin n))).card = n.choose p := by simp
  rw [← hc, Nat.cast_smul_eq_nsmul, ← sum_const]
  exact sum_congr rfl fun s hs => subset_power A _ s (mem_powersetCard.mp hs).2 u v

omit [Fintype Z] in
lemma atPower_line (A : Coeff n U H Z) (u v : U → ℝ) (t : ℝ) :
    atPower A (u + t • v) = ∑ p ∈ range (n+1), t^p • atPower (jet A u p) v := by
  rw [atPower_taylor]
  exact sum_congr rfl fun i _ => atPower_smul _ _ _

end LogRank.ScaleModel
