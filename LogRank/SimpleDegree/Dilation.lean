module
public import LogRank.SimpleDegree.Cover

/-! Degree bounds from a root subgroup and its distinct torus dilations. -/
@[expose] public section
noncomputable section
namespace LogRank.SimpleDegree
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical Matrix ComplexConjugate

variable {G I ι : Type} [Group G] [Fintype ι] [DecidableEq ι]


variable {F S : Type} [Field F] [Group S]

/-- Distinct scalings of a single additive root give orthogonal
translates. Only the value at 1 has to survive the representation. -/
theorem dilation_degree [Finite G] [Finite I] (U : URep G ι)
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y) (hz : U.mat (u 1) ≠ 1)
    (a : I → F) (ha : Function.Injective a) (g : I → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x)) :
    Nat.card I ≤ Fintype.card ι := by
  let H := Subgroup.closure (Set.range u)
  have hx (x : F) : u x ∈ H := Subgroup.subset_closure (Set.mem_range_self x)
  have : IsMulCommutative H := by
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    change u x * u y = u y * u x
    rw [← hadd,← hadd,add_comm]
  refine probe_bound U H _ (hx 1) hz g fun i j hij => ?_
  let t := (a j - a i)⁻¹
  have ht : a j * t = a i * t + 1 := by
    have h : (a j - a i) * t = 1 :=
      mul_inv_cancel₀ (sub_ne_zero.mpr (ha.ne hij.symm))
    rwa [sub_mul,sub_eq_iff_eq_add,add_comm] at h
  exact ⟨u t, u (a i * t), hx _, hg i t, by rw [hg, ht, hadd]⟩

/-- Central quotients preserve the lower bound. If the chosen root
element is central then there was at most one scaling to begin with. -/
theorem dilation_quotient [Finite I] [Finite S] [Nonempty ι]
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y) (hiu : Function.Injective u)
    (a : I → F) (ha : Function.Injective a) (g : I → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hk : p.ker ≤ center G)
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    Nat.card I ≤ Fintype.card ι := by
  by_cases hz : p (u 1) = 1
  · have h (i : I) : a i = 1 := by
      apply hiu
      apply mul_left_cancel (a := g i)
      have hm := mem_center_iff.mp (hk (MonoidHom.mem_ker.mpr hz)) (g i)
      rw [hg, mul_one] at hm
      exact hm.symm
    have : Subsingleton I := ⟨fun i j => ha ((h i).trans (h j).symm)⟩
    let _ := Fintype.ofFinite I
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr this |>.trans Fintype.card_pos
  exact dilation_degree (G := S) ⟨ρ,hu⟩ (p ∘ u)
    (by intro x y; simp [hadd])
    (fun he => hz ((map_eq_one_iff ρ hi).mp he))
    a ha (p ∘ g) (by intro i x; simp [← map_mul, hg])

variable [Finite F] [Nonempty ι]

lemma log_dilation {m q d s : ℕ} (hd : 1 ≤ d)
    (hq : q - 1 ≤ d) (hs : 0 < s) (hsm : s ≤ q^m) :
    log (s:ℝ) ≤ 2*(m:ℝ) * log (2*(d:ℝ))^2 := by
  have h₀ : 1/2 ≤ log (2*(d:ℝ)) := by
    simpa using (half_log (a := 2*d) (by omega))
  have h : (s:ℝ) ≤ (2*(d:ℝ))^m := by
    exact_mod_cast (hsm.trans (Nat.pow_le_pow_left (show q ≤ 2*d by omega) m))
  refine (log_le_log (by positivity) h).trans ?_
  rw [log_pow]
  have hl : log (2*(d:ℝ)) ≤ 2 * log (2*(d:ℝ))^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)).trans_eq (by ring)

/-- In order at most q^m, all q−1 dilations give constant 2m.
The ambient group and its quotient may coincide. -/
theorem dilation_order [Finite G] {m : ℕ}
    (u : F → G) (hadd : ∀ x y, u (x + y) = u x * u y) (hiu : Function.Injective u)
    (a : Fˣ → F) (ha : Function.Injective a) (g : Fˣ → G)
    (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (hG : Nat.card G ≤ Nat.card F ^ m)
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G)
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 2*(m:ℝ) * log (2*(Fintype.card ι:ℝ))^2 := by
  let _ := Finite.of_surjective _ hp
  have h := dilation_quotient u hadd hiu a ha g hg p hk ρ hi hu
  rw [Nat.card_units] at h
  exact log_dilation Fintype.card_pos h Nat.card_pos ((Nat.card_le_card_of_surjective _ hp).trans hG)

open Matrix

/-- Recognition from two explicit families of matrices. Any other
generators of the matrix group are irrelevant to the argument. -/
theorem matrix_dilation {n : Type} [DecidableEq n] [Fintype n]
    (G : Subgroup (GeneralLinearGroup n F))
    (u : F → GeneralLinearGroup n F) (hum : ∀ x, u x ∈ G)
    (hadd : ∀ x y, u (x + y) = u x * u y) (hiu : Function.Injective u)
    (a : Fˣ → F) (ha : Function.Injective a) (g : Fˣ → GeneralLinearGroup n F)
    (hgm : ∀ x, g x ∈ G) (hg : ∀ i x, u x * g i = g i * u (a i * x))
    (p : G →* S) (hp : Function.Surjective p) (hk : p.ker ≤ center G)
    (ρ : S →* Matrix ι ι ℂ) (hi : Function.Injective ρ)
    (hu : ∀ g, ρ g⁻¹ = (ρ g)ᴴ) :
    log (Nat.card S:ℝ) ≤ 2*(Fintype.card n:ℝ)^2 * log (2*(Fintype.card ι:ℝ))^2 := by
  have he : Function.Injective (fun x : G => x.val.val) :=
    fun _ _ h => Subtype.ext (Units.ext h)
  have h := dilation_order (fun x => (⟨u x,hum x⟩ : G))
    (fun x y => Subtype.ext (hadd x y))
    (fun _ _ h => hiu (congrArg Subtype.val h)) a ha
    (fun i => (⟨g i,hgm i⟩ : G)) (fun i x => Subtype.ext (hg i x))
    (matrix_size _ he) p hp hk ρ hi hu
  rwa [Nat.cast_pow] at h

end LogRank.SimpleDegree
