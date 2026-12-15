module

public import LogRank.ScaleTransfer.Complex

/-!
# Empirical averages and their support function

We thicken the space of empirical measures by Euclidean balls. A point
on the boundary of every ball containing it tests every atom by replacing
one observation at a time. The size needed depends only on the radius.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {L : ℕ} {D : Set (H → ℂ)} {M : ℝ}

def avg (a : Fin L → H → ℂ) : H → ℂ :=
  (((L:ℝ)⁻¹:ℝ):ℂ) • ∑ i, a i

def thick (L : ℕ) (D : Set (H → ℂ)) : Set (H → ℂ) :=
  {y | ∃ a : Fin L → H → ℂ, (∀ i, a i ∈ D) ∧ cnorm (y-avg a) ≤ 1/8}

omit [Fintype H] in
lemma avg_const (hL : 0 < (L:ℝ)) (d : H → ℂ) :
    avg (fun _ : Fin L => d) = d := by
  rw [avg,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast,inv_mul_cancel₀ (show (L:ℂ) ≠ 0 by
    exact_mod_cast hL.ne'),one_smul]

lemma thick_self (hL : 0 < (L:ℝ)) {d : H → ℂ} (hd : d ∈ D) : d ∈ thick L D := by
  refine ⟨fun _ => d,fun _ => hd,?_⟩
  rw [avg_const hL,sub_self,cnorm_zero]
  norm_num

lemma compact_thick (L : ℕ) (hD : IsCompact D) : IsCompact (thick L D) := by
  let A := {a : Fin L → H → ℂ | ∀ i, a i ∈ D}
  let B := {v : H → ℂ | cnorm v ≤ 1/8}
  have hA : IsCompact A := isCompact_pi_infinite (fun _ => hD)
  have hB : IsCompact B := compact_cball _ (by norm_num)
  have eq : thick L D = (fun p => avg p.1 + p.2) '' (A ×ˢ B) := by
    ext y
    constructor
    · rintro ⟨a,ha,hy⟩
      exact ⟨(a,y-avg a),⟨ha,hy⟩,add_sub_cancel _ _⟩
    rintro ⟨⟨a,v⟩,⟨ha,hv⟩,rfl⟩
    exact ⟨a,ha,by simpa only [add_sub_cancel_left] using (show cnorm v ≤ 1/8 from hv)⟩
  rw [eq]
  exact (hA.prod hB).image (by unfold avg; fun_prop)

lemma avg_bound (hL : 0 < (L:ℝ)) {a : Fin L → H → ℂ} (ha : ∀ i, cnorm (a i) ≤ M) :
    cnorm (avg a) ≤ M := by
  rw [avg,cnorm_real_smul,abs_of_pos (inv_pos.mpr hL)]
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ _ : Fin L, M := mul_le_mul_of_nonneg_left
      ((cnorm_sum _ _).trans (sum_le_sum fun i _ => ha i)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hL.ne']

lemma thick_bound (hL : 0 < (L:ℝ)) (hD : ∀ d ∈ D, cnorm d ≤ M-1)
    {y : H → ℂ} (hy : y ∈ thick L D) : cnorm y ≤ M := by
  obtain ⟨a,ha,h⟩ := hy
  have hu := avg_bound hL (a := a) fun i => hD _ (ha i)
  have hz := cnorm_add (y-avg a) (avg a)
  rw [sub_add_cancel] at hz
  linarith

omit [Fintype H] in
lemma avg_replace (a : Fin L → H → ℂ) (i : Fin L) (d : H → ℂ) :
    avg (Function.update a i d) = avg a + (((L:ℝ)⁻¹:ℝ):ℂ) • (d - a i) := by
  have he := sum_update_of_mem (mem_univ i) a (a i)
  rw [Function.update_eq_self] at he
  rw [avg,avg,sum_update_of_mem (mem_univ i),he,← smul_add]
  congr 1
  abel

lemma re_avg (x : H → ℂ) (a : Fin L → H → ℂ) :
    (x ⬝ᵥ avg a).re = (L:ℝ)⁻¹ * ∑ i, (x ⬝ᵥ a i).re := by
  rw [avg,dotProduct_smul,dotProduct_sum,smul_eq_mul,Complex.re_ofReal_mul,Complex.re_sum]

lemma upper_avg (hL : 0 < (L:ℝ)) {a : Fin L → H → ℂ} {x : H → ℂ} {b : ℝ}
    (ha : ∀ i, (x ⬝ᵥ a i).re ≤ b) : (x ⬝ᵥ avg a).re ≤ b := by
  rw [re_avg]
  calc
    _ ≤ (L:ℝ)⁻¹ * ∑ _ : Fin L, b := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i)
      (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hL.ne']

lemma lower_avg (hL : 0 < (L:ℝ)) {a : Fin L → H → ℂ} {x : H → ℂ} {b : ℝ}
    (ha : ∀ i, b ≤ (x ⬝ᵥ a i).re) : b ≤ (x ⬝ᵥ avg a).re := by
  rw [re_avg]
  calc
    _ = (L:ℝ)⁻¹ * ∑ _ : Fin L, b := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hL.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ha i) (by positivity)


lemma radial_size {y o x : H → ℂ} (hx : x ⬝ᵥ y = 1)
    (hr : y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x) : cnorm (y-o) = 1/8 := by
  have hp : 0 < cnorm x := (cnorm_nn x).lt_of_ne fun h => by
    rw [cnorm_eq_zero.mp h.symm,zero_dotProduct] at hx
    exact zero_ne_one hx
  rw [hr,cnorm_real_smul,cnorm_star,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']

lemma shift_bound (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    {x y o d : H → ℂ} (hu : cnorm x ≤ 1) (hx : x ⬝ᵥ y = 1)
    (hr : y-o = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x)
    (hd : cnorm d ≤ 2*M)
    (hfar : 1/8 ≤ cnorm (y - (o + (((L:ℝ)⁻¹:ℝ):ℂ) • d))) :
    (x ⬝ᵥ d).re ≤ 1/4 := by
  have hp : 0 < cnorm x := (cnorm_nn x).lt_of_ne fun h => by
    rw [cnorm_eq_zero.mp h.symm,zero_dotProduct] at hx
    exact zero_ne_one hx
  let Δ := (((L:ℝ)⁻¹:ℝ):ℂ) • d
  have hf : 1/8 ≤ cnorm (Δ - (y-o)) := by
    rw [← cnorm_neg,neg_sub]
    rwa [sub_add_eq_sub_sub] at hfar
  have h2 := pow_le_pow_left₀ (by norm_num) hf 2
  rw [cnorm_sub_sq,radial_size hx hr,hr,star_smul,star_star,
    Complex.star_def,Complex.conj_ofReal,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul] at h2
  unfold Δ at h2
  rw [smul_dotProduct,smul_eq_mul,Complex.re_ofReal_mul,dotProduct_comm d,cnorm_real_smul,
    abs_of_pos (inv_pos.mpr hL)] at h2
  have hi : (L:ℝ) * (x ⬝ᵥ d).re ≤ 4 * cnorm x * cnorm d^2 := by
    field_simp at h2
    linarith only [h2]
  rw [← mul_le_mul_iff_right₀ hL]
  have hd' := pow_le_pow_left₀ (cnorm_nn _) hd 2
  have hx' := mul_le_mul_of_nonneg_right hu (sq_nonneg (cnorm d))
  linarith only [hi,hd',hx',hML,sq_nonneg M]

theorem empirical_support (hL : 0 < (L:ℝ)) (hML : 128*M^2 ≤ L)
    (hD : ∀ d ∈ D, cnorm d ≤ M-1) {a : Fin L → H → ℂ} (ha : ∀ i, a i ∈ D)
    {x y : H → ℂ} (hu : cnorm x ≤ 1) (hx : x ⬝ᵥ y = 1)
    (hr : y-avg a = (((1/8:ℝ)/cnorm x:ℝ):ℂ) • star x)
    (hf : ∀ b : Fin L → H → ℂ, (∀ i, b i ∈ D) → 1/8 ≤ cnorm (y - avg b)) :
    (∀ i, 1/2 ≤ (x ⬝ᵥ a i).re) ∧ (∀ d ∈ D, (x ⬝ᵥ d).re ≤ 2) := by
  have h : ∀ d ∈ D, ∀ i, (x ⬝ᵥ d).re - (x ⬝ᵥ a i).re ≤ 1/4 := by
    intro d hd i
    rw [← Complex.sub_re,← dotProduct_sub]
    have hrep := hf (Function.update a i d) (by
      intro j
      by_cases h : j = i
      · simp [h,hd]
      simp [Function.update_of_ne h,ha])
    rw [avg_replace] at hrep
    exact shift_bound hL hML hu hx hr
      ((cnorm_sub _ _).trans (by linarith only [hD _ hd,hD _ (ha i)])) hrep
  have hc := (Complex.abs_re_le_norm _).trans (cs x (y-avg a))
  rw [radial_size hx hr,dotProduct_sub,hx,Complex.sub_re,Complex.one_re,abs_le] at hc
  constructor
  · intro i
    have hb := upper_avg hL (x := x) (a := a) (b := (x ⬝ᵥ a i).re + 1/4)
      (fun j => by linarith only [h _ (ha j) i])
    linarith only [hc.2,hb,hu]
  intro d hd
  have hb := lower_avg hL (x := x) (a := a) (b := (x ⬝ᵥ d).re - 1/4)
    (fun i => by linarith only [h _ hd i])
  linarith only [hc.1,hb,hu]

end LogRank.ScaleTransfer.Coord
