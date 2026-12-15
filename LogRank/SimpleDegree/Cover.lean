module
public import LogRank.SimpleDegree.SpecialLinear

/-! An embedded special linear subgroup detects degree in every central quotient. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {n F ι : Type} [Fintype n] [DecidableEq n] [Field F] [Fintype ι] [DecidableEq ι]

open Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {G S : Type} [Group G] [Group S] {a m : ℕ}

lemma not_central (f : Matrix.SpecialLinearGroup n F →* G)
    (hf : Function.Injective f) {i j : n} (hij : i ≠ j) :
    f (transvection hij 1) ∉ center G := by
  intro he
  apply one_ne_zero (α := F)
  apply (transvection_mem_center_iff hij 1).mp
  refine mem_center_iff.mpr fun g => hf ?_
  rw [map_mul,map_mul,mem_center_iff.mp he (f g)]

variable [Finite F] [Nonempty ι]

/-- A degree bound from a subgroup of controlled relative rank. Only
the order of the ambient group and survival of one transvection matter. -/
theorem via_sl [Finite S] (hn : 2 ≤ Fintype.card n)
    (f : Matrix.SpecialLinearGroup n F →* S)
    (hf : ∀ i j (h : i ≠ j), f (transvection h 1) ≠ 1)
    (hs : Nat.card S ≤ Nat.card F ^ m^2)
    (hm : m ≤ a * Fintype.card n)
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 18*(a:ℝ)^2 * log (2*(Fintype.card ι:ℝ))^2 := by
  have := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne n
  let V : URep (Matrix.SpecialLinearGroup n F) ι :=
    ⟨ρ.comp f,fun x => by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,map_inv,hu]⟩
  have hne : V.mat (transvection hij 1) ≠ 1 :=
    fun he => hf _ _ hij ((map_eq_one_iff ρ hi).mp he)
  have hh := ambient_bound V hij hne
  refine (log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hs)).trans ?_
  rw [Nat.cast_pow,log_pow,Nat.cast_pow]
  have hma : (m:ℝ) ≤ (a:ℝ) * Fintype.card n := by exact_mod_cast hm
  calc
    _ ≤ ((a:ℝ) * Fintype.card n)^2 * log (Nat.card F:ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hma _) (log_natCast_nonneg _)
    _ = (a:ℝ)^2 * ((Fintype.card n:ℝ)^2 * log (Nat.card F:ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (sq_nonneg (a:ℝ))).trans_eq (by ring)

theorem cover_bound [Finite G] (hn : 2 ≤ Fintype.card n)
    (e : Matrix.SpecialLinearGroup n F →* G) (he : Function.Injective e)
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G)
    (hg : Nat.card G ≤ Nat.card F ^ m^2) (hm : m ≤ a * Fintype.card n)
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 18*(a:ℝ)^2 * log (2*(Fintype.card ι:ℝ))^2 := by
  let _ := Finite.of_surjective p hp
  exact via_sl hn (p.comp e) (fun _ _ hij h => not_central e he hij
    (hk (MonoidHom.mem_ker.mpr h))) ((Nat.card_le_card_of_surjective p hp).trans hg) hm ρ hi hu

omit [Field F] [Group G] in
theorem matrix_size {d : Type} [Fintype d]
    (f : G → Matrix d d F) (hf : Function.Injective f) :
    Nat.card G ≤ Nat.card F ^ (Fintype.card d)^2 := by
  have hh := Nat.card_le_card_of_injective _ hf
  rwa [Nat.card_congr Matrix.of.symm,Nat.card_fun,Nat.card_fun,← pow_mul,
    Nat.card_eq_fintype_card (α := d),← sq] at hh

end LogRank.SimpleDegree
