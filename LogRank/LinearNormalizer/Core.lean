module
public import LogRank.LinearNormalizer.Factor
public import LogRank.LinearNormalizer.Central

/-! An index bound modulo a normal class-two group and the component product. -/
@[expose] public section
noncomputable section
namespace LogRank.LinearNormalizer
open Finset
open scoped Classical Pointwise

open GroupEntropy Subgroup Real
open scoped Classical commutatorElement Matrix ComplexConjugate

variable {D δ : Type} [Group D] [Fintype D] [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {U : URep D δ} {r : ℕ} {B : ℝ}


open Sections
variable {C : Subgroup D} {s t : Finset (Subgroup D)}

omit [Fintype D] in
lemma remove_inner (hc : Core C s)
    (hcent : centralizer (C ⊔ Joined s : Subgroup D) ≤ C ⊔ Joined s)
    (ht : t ⊆ s) (g : D) (hC : g ∈ centralizer C)
    (hI : ∀ L ∈ t, g ∈ inside L)
    (hE : ∀ L ∈ s, L ∉ t → g ∈ centralizer L) : g ∈ C ⊔ Joined s := by
  induction t using Finset.induction_on generalizing g with
  | empty =>
    have h (L : Subgroup D) (hL : g ∈ centralizer L) : L ≤ centralizer {g} :=
      fun x hx => mem_centralizer_singleton_iff.mpr (mem_centralizer_iff.mp hL x hx)
    have hP : C ⊔ Joined s ≤ centralizer {g} := sup_le (h C hC)
      (joined_le fun L hl => h L (hE L hl (notMem_empty _)))
    exact hcent (mem_centralizer_iff.mpr fun x hx =>
      (mem_centralizer_singleton_iff.mp (hP hx)).eq)
  | @insert L t hLt ih =>
    have hl := ht (mem_insert_self _ _)
    have ht' := (subset_insert L t).trans ht
    obtain ⟨x,hx,y,hy,rfl⟩ := Sections.mem_sup (L := L)
      (le_centralizer_iff.mpr le_rfl) (hI L (mem_insert_self _ _))
    have hxC := hc.central (le_joined hl hx)
    refine Subgroup.mul_mem _ ((show L ≤ C ⊔ Joined s from le_sup_of_le_right
      (le_joined hl)) hx) (ih ht' y ?_ ?_ ?_)
    · exact (Subgroup.mul_mem_cancel_left _ hxC).mp hC
    · intro J hj
      have hn : L ≠ J := fun he => hLt (he.symm ▸ hj)
      have hh := hc.commute L hl J (ht' hj) hn hx
      exact (Subgroup.mul_mem_cancel_left _ ((show centralizer J ≤ inside J from le_sup_right)
        hh)).mp (hI J (mem_insert_of_mem hj))
    intro J hj hn
    by_cases he : L = J
    · exact he ▸ hy
    exact (Subgroup.mul_mem_cancel_left _ (hc.commute L hl J hj he hx)).mp
      (hE J hj (by simp [Ne.symm he,hn]))

omit [Fintype D] in
lemma core_le (hc : Core C s)
    (hcent : centralizer (C ⊔ Joined s : Subgroup D) ≤ C ⊔ Joined s) :
    centralizer C ⊓ (⨅ L ∈ s, inside L) ≤ C ⊔ Joined s := by
  intro g hg
  exact remove_inner hc hcent (Subset.refl _) g hg.1
    (fun L hl => mem_iInf.mp (mem_iInf.mp hg.2 L) hl)
    (fun _ hl hn => (hn hl).elim)

lemma log_inf (H K : Subgroup D) :
    log ((H ⊓ K).index:ℝ) ≤ log (H.index:ℝ) + log (K.index:ℝ) := by
  refine (log_nat_mono index_pos index_inf_le).trans_eq ?_
  rw [Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr index_pos.ne')
    (Nat.cast_ne_zero.mpr index_pos.ne')]

lemma log_family (h : ∀ L ∈ s, log ((inside L).index:ℝ) ≤ B) :
    log ((⨅ L ∈ s, inside L).index:ℝ) ≤ s.card * B := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert L s hl ih =>
    rw [Finset.iInf_insert,card_insert_of_notMem hl,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm]
    exact (log_inf _ _).trans (add_le_add (h _ (mem_insert_self _ _))
      (ih (fun K hk => h K (mem_insert_of_mem hk))))

lemma core_log (hd : Controlled s B) (hb : 1 ≤ B) (hu : Function.Injective U.mat)
    (hp : Primitive U) (hc : Core C s)
    (hcent : centralizer (C ⊔ Joined s : Subgroup D) ≤ C ⊔ Joined s) :
    let T := log (Fintype.card δ:ℝ) * (1 + 4 * log (Fintype.card δ:ℝ))
    log ((C ⊔ Joined s).index:ℝ) ≤ (2*T+1)*T + s.card * (2 * B^2 + s.card) := by
  intro T
  refine (log_nat_mono index_pos (index_antitone (core_le hc hcent))).trans ?_
  let _ := hc.normal
  exact (log_inf _ _).trans (add_le_add (centralizer_bound hu hp hc.classTwo)
    (log_family (fun _ hl => inside_log hd hb hc hl)))

lemma budget_bound {x m : ℝ} (hb : 1 ≤ B) (hx : 0 ≤ x) (hr : x ≤ log (r:ℝ))
    (hm : 0 ≤ m) (h : m ≤ 4*x) :
    let T := x*(1+4*x)
    (2*T+1)*T + m*(2*B^2 + m) ≤ primitiveBudget r B := by
  intro T
  let z := 1+B+log (r:ℝ)
  have hz : 1 ≤ z := by unfold z; linarith
  have hz' : z ≤ z^2 := by nlinarith
  have hx' : x ≤ z := by unfold z; linarith
  have hB : B ≤ z := by unfold z; linarith
  have hB' : B^2 ≤ z^2 := pow_le_pow_left₀ (by linarith) hB 2
  have hT : T ≤ 5*z^2 := by
    unfold T
    exact (mul_le_mul hx' (show 1+4*x ≤ 5*z by linarith) (by linarith)
      (by linarith)).trans_eq (by ring)
  have hT' : 0 ≤ T := by unfold T; positivity
  have hz4 := pow_le_pow_right₀ hz (show 4 ≤ 5 by decide)
  calc
    _ ≤ (11*z^2)*(5*z^2) + (4*z^2)*(6*z^2) := by
      exact add_le_add (mul_le_mul (by linarith) hT hT' (by positivity))
        (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
    _ = 79*z^4 := by ring
    _ ≤ (10:ℝ)^5*z^5 := mul_le_mul (by norm_num) hz4 (by positivity) (by positivity)

lemma budget_ge (hb : 1 ≤ B) (r : ℕ) : B ≤ primitiveBudget r B := by
  unfold primitiveBudget
  have h := log_natCast_nonneg r
  have ht := pow_le_pow_right₀ (show 1 ≤ 1+B+log (r:ℝ) by linarith) (show 1 ≤ 5 by decide)
  rw [pow_one] at ht
  linarith

theorem core_bound_of_control (hd : Controlled s B) (hb : 1 ≤ B) (hu : Function.Injective U.mat)
    (hr : Fintype.card δ ≤ r) (hp : Primitive U) (hc : Core C s)
    (hcent : centralizer (C ⊔ Joined s : Subgroup D) ≤ C ⊔ Joined s) :
    log ((C ⊔ Joined s).index:ℝ) ≤ primitiveBudget r B := by
  let _ := hc.stable.normal
  obtain ⟨k,⟨P⟩⟩ := table_exists (Joined s)
  have hs := single_support P hu hc.commute hc.components (hp _ _ P)
  exact (core_log hd hb hu hp hc hcent).trans (budget_bound hb (log_natCast_nonneg _)
    (log_nat_mono Fintype.card_pos hr) (Nat.cast_nonneg _) hs)

theorem core_bound (hd : Dichotomy r B) (hb : 1 ≤ B) (hu : Function.Injective U.mat)
    (hr : Fintype.card δ ≤ r) (hp : Primitive U) (hc : Core C s)
    (hcent : centralizer (C ⊔ Joined s : Subgroup D) ≤ C ⊔ Joined s) :
    log ((C ⊔ Joined s).index:ℝ) ≤ primitiveBudget r B :=
  core_bound_of_control (fun _ hl => component_dichotomy hd hu hr hp hc hl)
    hb hu hr hp hc hcent

end LogRank.LinearNormalizer
