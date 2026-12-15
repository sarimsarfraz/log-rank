module

public import LogRank.ScaleTransfer.PairPower

/-!
# Using spare copies on ordinary perpendicular directions

A direction orthogonal to the signal can be placed in any position
of a group of spare copies. These placements are orthogonal to one
another. Averaging over them gains the square root of the group size.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H : Type} [Fintype H] {p : H → ℝ} {d : H → ℂ} {g m b : ℕ}
  {L : Gauge (Fin b → H)} {M F : ℝ} {S : Set (H → ℂ)}

omit [Fintype H] in
lemma star_lift (p : H → ℝ) : star (lift p) = lift p := by
  funext i
  simp [lift]

lemma avg_dot (p : H → ℝ) (d v : H → ℂ) (g : ℕ) :
    pw (g+1) v ⬝ᵥ avg (fun i => place i d (lift p)) =
      (v ⬝ᵥ d) * (v ⬝ᵥ lift p)^g := by
  rw [avg,dotProduct_smul,smul_eq_mul,dotProduct_sum]
  simp only [dot_pw_place,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [inv_mul_cancel_left₀ (by positivity)]

lemma avg_place (hp : vnorm p = 1) (hd : d ⬝ᵥ lift p = 0)
    (hs : cnorm d ^ 2 ≤ (g+1:ℝ)) :
    cnorm (avg (fun i : Fin (g+1) => place i d (lift p))) ≤ 1 := by
  let v := fun i : Fin (g+1) => place i d (lift p)
  have he : ∀ i, ∑ j, v i ⬝ᵥ star (v j) = ((cnorm d ^ 2 : ℝ):ℂ) := by
    intro i
    rw [sum_eq_single i]
    · rw [show v i = place i d (lift p) from rfl,star_place,dot_place_same,
        cnorm_mul,cnorm_mul,cnorm_lift,hp]
      simp
    · intro j _ hj
      rw [show v i = place i d (lift p) from rfl,show v j = place j d (lift p) from rfl,
        star_place,dot_place_distinct (Ne.symm hj),star_lift,hd,zero_mul,zero_mul]
    simp
  have hn : cnorm (∑ i, v i)^2 = (g+1:ℝ) * cnorm d^2 := by
    rw [cnorm_eq,star_sum,sum_dotProduct]
    simp only [dotProduct_sum,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one,
      Complex.ofReal_re,Complex.mul_re,Complex.one_re,Complex.ofReal_im,
      Complex.add_re,Complex.natCast_re,mul_zero,sub_zero]
  apply le_of_sq_le_sq _ zero_le_one
  rw [avg,cnorm_real_smul,abs_of_pos (by positivity),Nat.cast_add,Nat.cast_one,
    mul_pow,hn,inv_pow,inv_mul_le_iff₀ (by positivity),one_pow,mul_one,sq ((g:ℝ)+1)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

def localSet (p : H → ℝ) (F : ℝ) (S : Set (H → ℂ)) : Set (H → ℂ) :=
  {d | cnorm d ≤ 1 ∨ (d ⬝ᵥ lift p = 0 ∧ cnorm d ≤ F) ∨ d ∈ S}

def LocalBound (L : Gauge (Fin b → H)) (S : Set (H → ℂ)) (M : ℝ) : Prop :=
  ∀ d ∈ S, cnorm d ≤ M ∧ ∃ c, BlockAtom L d c ∧ 2^b*c ≤ 1

lemma local_unit (p : H → ℝ) (F : ℝ) (S : Set (H → ℂ)) :
    ∀ d, cnorm d ≤ 1 → d ∈ localSet p F S := fun _ hd => Or.inl hd

lemma local_phase (p : H → ℝ) (F : ℝ) (h : HasPhases S) : HasPhases (localSet p F S) := by
  intro d hd a ha
  rcases hd with hu|⟨ho,hb⟩|hd
  · exact Or.inl (by rwa [cnorm_smul,ha,one_mul])
  · exact Or.inr (Or.inl ⟨by rw [smul_dotProduct,smul_eq_mul,ho,mul_zero],
      by rwa [cnorm_smul,ha,one_mul]⟩)
  exact Or.inr (Or.inr (h d hd a ha))

lemma LocalBound.size (h : LocalBound L S M) (hM : 1 ≤ M) (hf : F ≤ M) (p : H → ℝ) :
    ∀ d ∈ localSet p F S, cnorm d ≤ M := by
  rintro d (hu|⟨_,hb⟩|hd)
  · exact hu.trans hM
  · exact hb.trans hf
  exact (h _ hd).1


lemma signal_group (L : Gauge (Fin b → H)) (hp : vnorm p = 1) (n : ℕ) :
    ReadGroup L n (fun v => (v ⬝ᵥ lift p)^n) 1 := by
  simpa only [cnorm_lift,hp,one_pow] using ReadGroup.plain L (lift p) n

lemma diluting_group (L : Gauge (Fin b → H)) (hp : vnorm p = 1)
    (hd : d ⬝ᵥ lift p = 0) (hs : cnorm d^2 ≤ (g+1:ℝ)) :
    ReadGroup L (g+1) (fun v => (v ⬝ᵥ d) * (v ⬝ᵥ lift p)^g) 1 := by
  apply ReadGroup.ordinary L zero_le_one
  intro n
  have hh := Reads.plain (id : (H → ℂ) → H → ℂ) (g+1) n
    (avg (fun i => place i d (lift p)))
  exact (hh.mono (avg_place hp hd hs)).congr fun v => avg_dot p d v _

lemma LocalBound.group (h : LocalBound L S M) (hb : 0 < b)
    (hp : vnorm p = 1) (hM : 1 ≤ M) (hg : F^2 ≤ (g+1:ℝ))
    (hd : d ∈ localSet p F S) (m : ℕ) :
    ReadGroup L (m*(g+1)) (fun v => (v ⬝ᵥ d)^m * (v ⬝ᵥ lift p)^(m*g)) (M^b) := by
  by_cases ho : d ⬝ᵥ lift p = 0 ∧ cnorm d ≤ F
  · have h2 := (pow_le_pow_left₀ (cnorm_nn _) ho.2 2).trans hg
    have hh := (diluting_group L hp ho.1 h2).pow m
    refine (hh.mono (by rw [one_pow]; exact one_le_pow₀ hM)).congr fun v => ?_
    rw [mul_pow,← pow_mul,Nat.mul_comm g]
  have hh : ReadGroup L m (fun v => (v ⬝ᵥ d)^m) (M^b) := by
    rcases hd with hu|h'|hd
    · exact (ReadGroup.plain L _ _).mono
        ((pow_le_one₀ (cnorm_nn _) hu).trans (one_le_pow₀ hM))
    · exact False.elim (ho h')
    obtain ⟨hm,c,hc,he⟩ := h d hd
    simpa only [one_pow,mul_one] using ReadGroup.repeat_atom hc hb hM hm
      (le_refl (1:ℝ)) (by rwa [one_pow]) m
  have hx := hh.mul (signal_group L hp (m*g))
  rw [mul_one] at hx
  rwa [Nat.mul_add,Nat.mul_one,Nat.add_comm]

end LogRank.ScaleTransfer.Coord
