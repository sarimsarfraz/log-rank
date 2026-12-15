module

public import LogRank.ScaleTransfer.Tensor

/-!
# Inserting one vector among identical copies

Keeping the positions distinct gives exact diagonal and off-diagonal
inner products. No estimate depends on the coordinate dimension.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {H I : Type} [Fintype H] [Fintype I] {n : ℕ}

def place (r : Fin (n+1)) (z x : H → ℂ) : (Fin (n+1) → H) → ℂ :=
  fun a => ∏ i, (if i = r then z else x) (a i)

def placed (r : Fin (n+1)) (z : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :=
  mix c (fun i => place r z (v i))

lemma dot_word {m : ℕ} (x y : Fin m → H → ℂ) :
    (fun a : Fin m → H => ∏ i, x i (a i)) ⬝ᵥ (fun a => ∏ i, y i (a i)) =
    ∏ i, x i ⬝ᵥ y i := by
  simp only [dotProduct, ← prod_mul_distrib, Fintype.prod_sum]

lemma dot_place_pw (r : Fin (n+1)) (z x y : H → ℂ) :
    place r z x ⬝ᵥ pw (n+1) y = (z ⬝ᵥ y) * (x ⬝ᵥ y)^n := by
  unfold place pw
  rw [dot_word (fun i => if i = r then z else x) (fun _ => y),
    ← mul_prod_erase _ _ (mem_univ r),ite_eq_left rfl]
  have he : ∀ i ∈ univ.erase r, (if i = r then z else x) ⬝ᵥ y = x ⬝ᵥ y :=
    fun _ hi => by rw [ite_eq_right (mem_erase.mp hi).1]
  rw [prod_eq_pow_card he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp

lemma dot_pw_place (r : Fin (n+1)) (z x y : H → ℂ) :
    pw (n+1) y ⬝ᵥ place r z x = (y ⬝ᵥ z) * (y ⬝ᵥ x)^n := by
  rw [dotProduct_comm,dot_place_pw,dotProduct_comm z,dotProduct_comm x]

omit [Fintype H] in
lemma star_place (r : Fin (n+1)) (z x : H → ℂ) :
    star (place r z x) = place r (star z) (star x) := by
  funext a
  simp only [place, Pi.star_apply, Complex.star_def, map_prod]
  exact prod_congr rfl fun i _ => by split <;> rfl

lemma dot_place_same (r : Fin (n+1)) (z w x y : H → ℂ) :
    place r z x ⬝ᵥ place r w y = (z ⬝ᵥ w) * (x ⬝ᵥ y)^n := by
  unfold place
  rw [dot_word (fun i => if i = r then z else x) (fun i => if i = r then w else y),
    ← mul_prod_erase _ _ (mem_univ r), ite_eq_left rfl,ite_eq_left rfl]
  have he : ∀ i ∈ univ.erase r,
      (if i = r then z else x) ⬝ᵥ (if i = r then w else y) = x ⬝ᵥ y :=
    fun _ hi => by rw [ite_eq_right (mem_erase.mp hi).1,ite_eq_right (mem_erase.mp hi).1]
  rw [prod_eq_pow_card he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  simp

lemma dot_place_distinct {r s : Fin (n+1)} (hrs : r ≠ s) (z w x y : H → ℂ) :
    place r z x ⬝ᵥ place s w y = (z ⬝ᵥ y) * (x ⬝ᵥ w) * (x ⬝ᵥ y)^(n-1) := by
  have hs := mem_erase.mpr ⟨Ne.symm hrs,mem_univ _⟩
  unfold place
  rw [dot_word (fun i => if i = r then z else x) (fun i => if i = s then w else y),
    ← mul_prod_erase _ _ (mem_univ r),ite_eq_left rfl,ite_eq_right hrs,
    ← mul_prod_erase _ _ hs,ite_eq_right (Ne.symm hrs),ite_eq_left rfl]
  have he : ∀ i ∈ (univ.erase r).erase s,
      (if i = r then z else x) ⬝ᵥ (if i = s then w else y) = x ⬝ᵥ y := by
    intro i hi
    rw [ite_eq_right (mem_erase.mp (mem_erase.mp hi).2).1,ite_eq_right (mem_erase.mp hi).1]
  rw [prod_eq_pow_card he,card_erase_of_mem hs,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin, Nat.add_sub_cancel, mul_assoc]

lemma placed_same (r : Fin (n+1)) (z : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    placed r z v c ⬝ᵥ star (placed r z v c) =
      ((cnorm z ^ 2 * cnorm (copies v c n)^2 : ℝ):ℂ) := by
  have he : cnorm (placed r z v c) = cnorm (mix c fun i => pair z (pw n (v i))) := by
    apply norm_mix_eq
    intro i j
    rw [star_place,star_pair,dot_place_same,dot_pair,star_pw,dot_pw]
  have hv : mix c (fun i => pair z (pw n (v i))) = pair z (copies v c n) := by
    funext a
    simp only [mix,pair,copies, Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [cnorm_mul,he,hv,cnorm_pair,mul_pow]

lemma placed_distinct {r s : Fin (n+1)} (hrs : r ≠ s) (z : H → ℂ)
    (v : I → H → ℂ) (c : I → ℂ) :
    placed r z v c ⬝ᵥ star (placed s z v c) =
      ((cnorm (copies v (fun i => c i * (v i ⬝ᵥ star z)) (n-1)) ^ 2:ℝ):ℂ) := by
  rw [← cnorm_mul]
  unfold placed copies
  rw [star_mix,star_mix,mix_dot,mix_dot]
  refine sum_congr rfl fun i _ => ?_
  simp only [dot_mix,Pi.star_apply,star_place,dot_place_distinct hrs,star_pw,dot_pw,
    Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul, dotProduct_comm (v j) (star z), ← star_dotProduct, dotProduct_comm (star (v j)) z]
  ring

lemma placed_pw (r : Fin (n+1)) (z y : H → ℂ) (v : I → H → ℂ) (c : I → ℂ) :
    pw (n+1) y ⬝ᵥ placed r z v c = (y ⬝ᵥ z) * (pw n y ⬝ᵥ copies v c n) := by
  simp only [placed,copies,dot_mix,dot_pw_place,dot_pw,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end LogRank.ScaleTransfer.Coord
