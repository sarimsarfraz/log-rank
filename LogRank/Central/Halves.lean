module

public import LogRank.Central.Bilateral
import Mathlib.Tactic.Group

/-!
# The case of an odd central quotient

Write x = z a² with z central. The map y ↦ z a y a sends 1 to x.
The identity (ab)(ba) = (ba)(ab) gives symmetry, and centrality of
commutators makes all these maps commute.
-/
@[expose] public section
noncomputable section
open scoped Classical commutatorElement
namespace LogRank
namespace Central

variable {G : Type} [Group G]

lemma commute_pair (h : ClassTwo G) (a b : G) :
    a * b * (b * a) = b * a * (a * b) := by
  have hc := Subgroup.mem_center_iff.mp (h a b) (b * a)
  have he : ⁅a, b⁆ * (b * a) = a * b := by rw [commutatorElement_def]; group
  calc
    _ = ⁅a, b⁆ * (b * a) * (b * a) := by rw [he]
    _ = _ := by rw [← hc, mul_assoc, he]

lemma switch_conjugation (h : ClassTwo G) (a b z : G) :
    a * b * z * (a * b)⁻¹ = b * a * z * (b * a)⁻¹ := by
  have hc : z * ((b * a)⁻¹ * (a * b)) = ((b * a)⁻¹ * (a * b)) * z := by
    simpa only [commutatorElement_def, inv_inv, mul_inv_rev, mul_assoc] using
      Subgroup.mem_center_iff.mp (h a⁻¹ b⁻¹) z
  calc
    _ = (b * a) * (((b * a)⁻¹ * (a * b)) * z) * (a * b)⁻¹ := by group
    _ = _ := by rw [← hc]; group

lemma bilateral_of_symmetric (h : ClassTwo G) (L R : G → G)
    (h1 : ∀ x, L x * R x = x) (hs : ∀ x y, L x * y * R x = L y * x * R y) :
    Bilateral G := by
  refine ⟨L, R, h1, ?_⟩
  intro x y z
  have he (x y z : G) :
      L x * (L y * z * R y) * R x =
        (L x * L y * z * (L x * L y)⁻¹) * (L x * y * R x) := by
    calc
      _ = (L x * L y * z * (L x * L y)⁻¹) * (L x * (L y * R y) * R x) := by group
      _ = _ := by rw [h1]
  rw [he, he y x, switch_conjugation h, hs]

theorem bilateral_of_halves (h : ClassTwoHalves G) : Bilateral G := by
  obtain ⟨hc, hhalf⟩ := h
  choose a ha using hhalf
  let z x := x / (a x * a x)
  have hz (x y : G) : y * z x = z x * y := Subgroup.mem_center_iff.mp (ha x) y
  have he (x : G) : z x * (a x * a x) = x := div_mul_cancel _ _
  refine bilateral_of_symmetric hc (fun x => z x * a x) a (fun x => ?_) ?_
  · rw [mul_assoc, he]
  have aux (x y : G) :
      z x * a x * y * a x = z x * z y * (a x * a y * (a y * a x)) := by
    calc
      _ = z x * a x * (z y * (a y * a y)) * a x := by rw [he]
      _ = z x * (a x * z y) * (a y * a y) * a x := by simp only [mul_assoc]
      _ = _ := by rw [hz]; simp only [mul_assoc]
  intro x y
  rw [aux, aux y x, commute_pair hc, hz x (z y)]

lemma square_of_odd (h : Odd (Nat.card G)) (x : G) : ∃ y : G, y * y = x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨x ^ (n + 1), ?_⟩
  rw [← pow_add, show n + 1 + (n + 1) = Nat.card G + 1 by omega, pow_succ,
    pow_card_eq_one', one_mul]

lemma halves_of_odd_quotient (hc : ClassTwo G)
    (h : Odd (Nat.card (G ⧸ Subgroup.center G))) : ClassTwoHalves G := by
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨y, hy⟩ := square_of_odd h (QuotientGroup.mk x)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨a, QuotientGroup.eq_iff_div_mem.mp ?_⟩
  rw [QuotientGroup.mk_mul]
  exact hy.symm

lemma halves_of_odd (hc : ClassTwo G) (h : Odd (Nat.card G)) : ClassTwoHalves G := by
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨a, ha⟩ := square_of_odd h x
  exact ⟨a, by simp [ha]⟩

lemma pow_commutation (hc : ClassTwo G) (x y : G) (n : ℕ) :
    x ^ n * y = ⁅x, y⁆ ^ n * y * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxy : x * y = ⁅x, y⁆ * y * x := by rw [commutatorElement_def]; group
    rw [pow_succ, pow_succ', mul_assoc, hxy, ← mul_assoc, ← mul_assoc,
      Subgroup.mem_center_iff.mp (hc x y), mul_assoc _ (x ^ n) y, ih]
    simp only [mul_assoc]

/-- No parity restriction is imposed on the center, or on the entire group. -/
lemma halves_of_odd_commutators [Fintype G] (hc : ClassTwo G)
    (h : ∀ x y : G, Odd (orderOf ⁅x, y⁆)) : ClassTwoHalves G := by
  refine ⟨hc, fun x => ?_⟩
  let m := ∏ y : G, orderOf ⁅x, y⁆
  have hm : Odd m :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun y _ => h x y)
  have hcx : x ^ m ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr fun y => ?_
    have hpow : ⁅x, y⁆ ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem (fun z : G => orderOf ⁅x, z⁆) (Finset.mem_univ y))
    rw [pow_commutation hc, hpow, one_mul]
  obtain ⟨n, hn⟩ := hm
  refine ⟨x ^ (n + 1), ?_⟩
  rw [← pow_add, show n + 1 + (n + 1) = m + 1 by omega, pow_succ,
    div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  exact (Subgroup.center G).inv_mem hcx

end Central
end LogRank
