module
public import LogRank.ClassicalDegree.Order
public import LogRank.ClassicalDegree.Isotropy
public import LogRank.SimpleDegree.Dilation

/-!
# A root subgroup with square dilations

A single additive root can detect the field size in bounded dimension.
It suffices that the derived subgroup contains the root and all square
dilations. A Weyl element reversing a torus gives these commutators.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup Real
open scoped Classical Matrix MatrixGroups commutatorElement

variable {n t F ι : Type} [Fintype n] [DecidableEq n] [Fintype t] [DecidableEq t]
  [Field F] [Fintype ι] [DecidableEq ι]



open Finset

lemma unit_squares [Finite F] :
    ∃ (I : Type) (_ : Finite I) (a : I → Fˣ),
      Function.Injective (fun i => (a i : F)^2) ∧ Nat.card F - 1 ≤ 2 * Nat.card I := by
  let _ := Fintype.ofFinite F
  let S := univ.image (fun x : F => x^2)
  let T := univ.image (fun x : Fˣ => (x:F)^2)
  have hs : S ⊆ insert 0 T := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    by_cases hx : x = 0
    · simp [hx]
    exact mem_insert_of_mem (mem_image.mpr ⟨Units.mk0 x hx,mem_univ _,rfl⟩)
  have h : ∀ i : T, ∃ u : Fˣ, (u:F)^2 = i.val := by
    intro i
    obtain ⟨u,_,hu⟩ := mem_image.mp i.property
    exact ⟨u,hu⟩
  choose a ha using h
  refine ⟨T,inferInstance,a,?_,?_⟩
  · intro i j he
    exact Subtype.ext ((ha i).symm.trans (he.trans (ha j)))
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hh := (card_le_card hs).trans (card_insert_le _ _)
  have hc : Fintype.card F < 2 * S.card := squares_large
  omega

lemma square_scale_log {d q s : ℕ} (hd : 0 < d)
    (hq : q - 1 ≤ 2*d) (hs : 0 < s) (hm : s ≤ q^16) :
    log (s:ℝ) ≤ 162 * log (2*(d:ℝ))^2 := by
  have h := SimpleDegree.log_dilation (by omega : 1 ≤ 2*d) hq hs hm
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : log 2 ≤ log (2*(d:ℝ)) := log_le_log (by norm_num) (by linarith)
  have he : log (2*((2*d:ℕ):ℝ)) = log 2 + log (2*(d:ℝ)) := by
    push_cast
    rw [log_mul (by norm_num) (by positivity)]
  rw [he] at h
  have h₀ : 0 ≤ log 2 := log_nonneg (by norm_num)
  norm_num at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ 3*log (2*(d:ℝ)) + log 2 by linarith),
    sq_nonneg (log (2*(d:ℝ)))]

variable {G : Type} [Group G] [Finite G] [Finite F]

lemma square_dilation (u : F → G) (ha : ∀ x y, u (x+y) = u x * u y)
    (hi : Function.Injective u) (D : Fˣ → G)
    (hd : ∀ i x, u x * D i = D i * u ((i:F)^2 * x)) (hc : Nat.card G ≤ Nat.card F^16) :
    QuotientOrder G 162 := by
  intro S ι _ _ _ _ p hp hk ρ hρ hu
  let _ := Finite.of_surjective _ hp
  obtain ⟨I,_,a,hai,hf⟩ := unit_squares (F := F)
  have h := SimpleDegree.dilation_quotient u ha hi _ hai (fun i => D (a i))
    (fun i => hd (a i)) p hk ρ hρ hu
  exact square_scale_log Fintype.card_pos (hf.trans (Nat.mul_le_mul_left 2 h))
    Nat.card_pos ((Nat.card_le_card_of_surjective _ hp).trans hc)


omit [Finite F] [Finite G] in
lemma reversed_torus (D W : G) (h : D * W * D = W) : D * D ∈ _root_.commutator G := by
  have e : D * D = ⁅D,W⁆ := by
    have hw : W * D⁻¹ = D * W := (eq_mul_inv_iff_mul_eq.mpr h).symm
    rw [commutatorElement_def,mul_assoc D W,hw,← mul_assoc,mul_assoc,mul_inv_cancel,mul_one]
  rw [e,_root_.commutator_def]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

omit [Finite F] [Finite G] in
lemma root_derived (u : F → G) (ha : ∀ x y, u (x+y) = u x * u y) (D : G)
    {a : F} (hne : a ≠ 1) (hd : ∀ x, u x * D = D * u (a*x)) (z : F) :
    u z ∈ _root_.commutator G := by
  let x := z / (a-1)
  have hz : a*x = z+x := by
    have := mul_div_cancel₀ z (sub_ne_zero.mpr hne)
    change (a-1)*x = z at this
    rw [sub_mul,one_mul,sub_eq_iff_eq_add] at this
    exact this
  have e : u z = ⁅D⁻¹,u x⁆ := by
    rw [commutatorElement_def,inv_inv,mul_assoc D⁻¹,hd,inv_mul_cancel_left,hz,ha,
      mul_inv_cancel_right]
  rw [e,_root_.commutator_def]
  exact commutator_mem_commutator (mem_top _) (mem_top _)

omit [Finite F] [Finite G] in
lemma dilation_sq (u : F → G) (D : Fˣ → G)
    (hd : ∀ i x, u x * D i = D i * u ((i:F)*x)) (i : Fˣ) (x : F) :
    u x * (D i * D i) = (D i * D i) * u ((i:F)^2 * x) := by
  rw [← mul_assoc,hd,mul_assoc,hd,← mul_assoc,pow_two,mul_assoc (i:F)]

theorem torus_order (u : F → G) (ha : ∀ x y, u (x+y) = u x * u y)
    (hi : Function.Injective u) (D : Fˣ → G)
    (hd : ∀ i x, u x * D i = D i * u ((i:F) * x)) (W : G)
    (hw : ∀ i, D i * W * D i = W) (hc : Nat.card G ≤ Nat.card F^16) :
    QuotientOrder G 162 ∧ QuotientOrder (_root_.commutator G) 162 := by
  refine ⟨square_dilation u ha hi (fun i => D i * D i) (dilation_sq u D hd) hc,?_⟩
  have hs := (Nat.card_le_card_of_injective _ (_root_.commutator G).subtype_injective).trans hc
  by_cases hi' : ∃ i : Fˣ, (i:F) ≠ 1
  · obtain ⟨i,hi'⟩ := hi'
    exact square_dilation (fun x => (⟨u x,root_derived u ha (D i) hi' (hd i) x⟩ :
      _root_.commutator G)) (fun x y => Subtype.ext (ha x y))
      (fun _ _ h => hi (congrArg Subtype.val h)) (fun i => ⟨D i * D i,reversed_torus _ _ (hw i)⟩)
      (fun i x => Subtype.ext (dilation_sq u D hd i x)) hs
  push Not at hi'
  have hsub : Subsingleton Fˣ := ⟨fun x y => Units.ext ((hi' x).trans (hi' y).symm)⟩
  have hh : Nat.card Fˣ = 1 := by simp
  rw [Nat.card_units] at hh
  exact tiny (hs.trans ((Nat.pow_le_pow_left (show Nat.card F ≤ 4 by omega) 16).trans
    (Nat.pow_le_pow_right (by decide) (by decide))))

end LogRank.ClassicalDegree
