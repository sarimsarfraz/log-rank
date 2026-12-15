module

public import LogRank.Nilpotent.Orbit
public import LogRank.Nilpotent.Generators

/-!
# Short records determine each image matrix

A group element fixing the vectors obtained from words of length below
the nilpotency class acts trivially. Its commutators with the generators
fix one fewer level of vectors and lie one step lower in the upper
central series.
-/
@[expose] public section
noncomputable section
open scoped Classical Matrix commutatorElement
open Finset LogRank.GroupEntropy
namespace LogRank.Nilpotent

variable {G ι : Type} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
  {U : URep G ι} {v : ι → ℂ} {X : Finset G} {g x : G} {c : ℕ}

omit [Finite G] in
lemma commute_of_commutator (h : U.mat ⁅g⁻¹,x⁻¹⁆ = 1) : Commute (U.mat g) (U.mat x) := by
  have he : x * g * ⁅g⁻¹,x⁻¹⁆ = g * x := by
    rw [commutatorElement_def, inv_inv, inv_inv]
    simp only [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel, one_mul]
  have hm := congrArg U.mat he
  rw [map_mul, h, mul_one, map_mul, map_mul] at hm
  exact hm.symm

lemma commute_closure (h : ∀ x ∈ X, Commute (U.mat g) (U.mat x))
    {y} (hy : y ∈ Subgroup.closure (X : Set G)) : Commute (U.mat g) (U.mat y) := by
  let P (t : G) := Commute (U.mat g) (U.mat t)
  have h1 : P 1 := by unfold P; rw [map_one]; exact Commute.one_right _
  have hm : ∀ x y, P x → P y → P (x*y) := by
    intro x y hx hy
    unfold P
    rw [map_mul]
    exact Commute.mul_right hx hy
  exact Subgroup.closure_induction (p := fun x _ => P x) h h1
    (fun x y _ _ => hm x y) (fun _ _ => inverse_closed h1 hm) hy

lemma fixes_all (hd : Detects U v) (hx : Covers X (line U v))
    (h : ∀ x ∈ X, Commute (U.mat g) (U.mat x)) (hf : act U g v = v) : U.mat g = 1 := by
  apply hd
  intro y
  obtain ⟨t,ht,j,hj,rfl⟩ := hx y
  obtain ⟨z,hz⟩ := mem_line.mp hj
  have he : act U g (act U t v) = act U t (act U g v) := by
    rw [act_eq, act_eq, act_eq, act_eq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (commute_closure h ht).eq]
  rw [act_mul, hz, map_smul, map_smul, he, hf]

omit [Finite G] in
lemma commutator_fixes (hg : act U g v = v) (h : act U g (act U x v) = act U x v) :
    act U ⁅g⁻¹,x⁻¹⁆ v = v := by
  rw [commutatorElement_def, inv_inv, inv_inv, act_mul, act_mul, act_mul, h, ← act_mul U x⁻¹,
    inv_mul_cancel, act_one]
  simpa only [hg] using (show act U g⁻¹ (act U g v) = v by
    rw [← act_mul, inv_mul_cancel, act_one])

lemma detect_words (hd : Detects U v) (hx : Covers X (line U v))
    (hc : g ∈ Subgroup.upperCentralSeries G c)
    (hf : ∀ w ∈ words X c, act U g (act U w v) = act U w v) : U.mat g = 1 := by
  induction c generalizing g with
  | zero =>
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hc
    rw [hc,map_one]
  | succ c ih =>
    apply fixes_all hd hx
    · intro x hxin
      apply commute_of_commutator
      apply ih (Subgroup.mem_upperCentralSeries_succ_iff.mp
        ((Subgroup.upperCentralSeries G (c+1)).inv_mem hc) x⁻¹)
      intro w hw
      exact commutator_fixes (hf w (words_mono X c hw)) (by
        rw [← act_mul U x]
        exact hf _ (mem_words hxin hw))
    simpa only [act_one] using hf 1 (by rw [words]; exact mem_insert_self _ _)

lemma record_separates (hn : Subgroup.upperCentralSeries G c = ⊤) (hd : Detects U v)
    (hx : Covers X (line U v)) {a b : G}
    (he : ∀ w ∈ words X c, act U a (act U w v) = act U b (act U w v)) :
    U.mat a = U.mat b := by
  have hh : U.mat (a⁻¹*b) = 1 := by
    refine detect_words hd hx (by rw [hn]; trivial) ?_
    intro w hw
    rw [act_mul, ← he _ hw, ← act_mul, inv_mul_cancel, act_one]
  calc
    _ = U.mat a * U.mat (a⁻¹*b) := by rw [hh,mul_one]
    _ = _ := by rw [← map_mul, mul_inv_cancel_left]

lemma records_bound (hn : Subgroup.upperCentralSeries G c = ⊤) (hd : Detects U v)
    (hx : Covers X (line U v)) :
    Nat.card (Set.range U.mat) ≤ Nat.card (orbit U v) ^ (words X c).card := by
  let F (a : Set.range U.mat) (w : words X c) : orbit U v :=
    ⟨act U a.property.choose (act U w v), ⟨a.property.choose * (w : G), act_mul _ _ _ _⟩⟩
  have hinj : Function.Injective F := by
    intro a b he
    apply Subtype.ext
    rw [← a.property.choose_spec, ← b.property.choose_spec]
    exact record_separates hn hd hx fun w hw =>
      congrArg Subtype.val (congrFun he ⟨w,hw⟩)
  have h := Nat.card_le_card_of_injective F hinj
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ↥(words X c)), Fintype.card_coe] at h
  exact h

end LogRank.Nilpotent
