module
public import LogRank.DyadicRestrict.Projection
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# A trial noise on each new generated subgroup
-/

@[expose] public section
noncomputable section
namespace LogRank.Dyadic
open Entropy Entropy.Law Finset Real
open scoped Classical ComplexConjugate

/-- The retraction is needed even when the original support generated the full space. -/
theorem retract_binary {B : Type} [AddCommGroup B] (hB : ∀ b : B, b+b=0)
    (V : AddSubgroup B) : ∃ r : B →+ V, ∀ v : V, r v.val = v := by
  let : Module (ZMod 2) B := AddCommGroup.zmodModule (by simpa only [two_nsmul] using hB)
  let : Module (ZMod 2) V := AddCommGroup.zmodModule (fun v => by
    rw [two_nsmul]
    exact Subtype.ext (hB v.val))
  let i := V.subtype.toZModLinearMap 2
  have hi : Function.Injective i := V.subtype_injective
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective (K := ZMod 2) (V := V) (V' := B) i
    (by rw [LinearMap.ker_eq_bot]; exact hi)
  exact ⟨r.toAddMonoidHom,fun v => LinearMap.congr_fun hr v⟩

variable {A B : Type} [Fintype A] [AddCommGroup A] [Fintype B] [AddCommGroup B]
    {p w : Law A} {N T : ℕ} {ε : ℝ}

omit [Fintype A] [Fintype B] in
theorem retract_surj {φ : A →+ B} {V : AddSubgroup B} (hv : V ≤ φ.range)
    {r : B →+ V} (hr : ∀ v : V, r v.val = v) : Function.Surjective (r.comp φ) := by
  intro b
  obtain ⟨a,ha⟩ := hv b.property
  exact ⟨a,by rw [AddMonoidHom.comp_apply,ha,hr]⟩

/-- Assign each output letter the smallest exponential price among its preimages.
The same test works for all retractions, and no inverse to the quotient map is needed. -/
theorem common_test (φ : A →+ B) (hw : ∀ a, 0 < w a) (N : ℕ) :
    ∃ g : B → ℝ, (∀ a, g (φ a) ≤ exp (price w N a)) ∧
      ∀ V : AddSubgroup B, V ≤ φ.range →
        ∀ r : B →+ V, (∀ v : V, r v.val = v) →
        ∀ v : V, exp (price (w.push (r.comp φ)) N v) ≤ g v.val := by
  let u (a : A) := exp (price w N a)
  have hb (b : B) : ∃ y : ℝ, (∀ a, φ a = b → y ≤ u a) ∧
      (b ∈ φ.range → ∃ a, φ a = b ∧ u a = y) := by
    by_cases h : b ∈ φ.range
    · obtain ⟨a,ha⟩ := h
      obtain ⟨c,hc,hm⟩ := exists_min_image (univ.filter fun x => φ x = b) u
        ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      exact ⟨u c,fun t ht => hm t (mem_filter.mpr ⟨mem_univ _,ht⟩),
        fun _ => ⟨c,(mem_filter.mp hc).2,rfl⟩⟩
    · exact ⟨0, fun _ h' => (h ⟨_,h'⟩).elim, fun hh => (h hh).elim⟩
  choose g hg hmin using hb
  refine ⟨g,fun a => hg _ a rfl,?_⟩
  intro V hv r hr v
  obtain ⟨a,ha,he⟩ := hmin v.val (hv v.property)
  have hs := exp_le_exp.mpr (price_push_le (r.comp φ) hw N a)
  rw [AddMonoidHom.comp_apply,ha,hr] at hs
  exact hs.trans_eq he

private lemma E_log_le {X : Type} [Fintype X] (μ : Law X) {f : X → ℝ}
    {b : ℝ} (hb : 0 < b) (hf : ∀ x, 0 < f x) (hm : μ.E f ≤ b) :
    μ.E (fun x => log (f x)) ≤ log b := by
  have h := μ.E_mono (f := fun x => log (f x) - log b)
    (g := fun x => b⁻¹ * f x - 1) (fun x _ => by
      rw [← log_div (hf x).ne' hb.ne',mul_comm,← div_eq_mul_inv]
      exact log_le_sub_one_of_pos (div_pos (hf x) hb))
  rw [E_sub,E_const,E_sub,E_const,E_mul_left] at h
  have hu : b⁻¹ * μ.E f ≤ 1 := by rw [mul_comm,← div_eq_mul_inv,div_le_one hb]; exact hm
  linarith only [h,hu]

/-- The input relation asks only for equality of class weights in expectation.
The supports may shrink to different subspaces after different restrictions. -/
theorem projected_trials {X : Type} [Fintype X] (μ : Law X)
    (hB : ∀ b : B, b+b = 0) (φ : A →+ B)
    (V : X → AddSubgroup B) (hv : ∀ x, V x ≤ φ.range)
    (p : Law A) (q : ∀ x, Law (V x))
    (hq : ∀ g : B → ℝ, μ.E (fun x => (q x).E (fun b => g b.val)) = p.E (fun a => g (φ a)))
    (hw : ∀ a, 0 < w a) (N T : ℕ) (he : 0 ≤ ε) :
    ∃ v : ∀ x, Law (V x), (∀ x b, 0 < v x b) ∧
      μ.E (fun x => potential (q x) (v x) N T ε) ≤ potential p w N T ε := by
  choose r hr using fun x => retract_binary hB (V x)
  let v := fun x => w.push ((r x).comp φ)
  refine ⟨v,fun x => push_pos _ (retract_surj (hv x) (hr x)) hw,?_⟩
  obtain ⟨g,hg,hg'⟩ := common_test φ hw N
  have hm : μ.E (fun x => Z (q x) (v x) N) ≤ Z p w N := by
    calc
      _ ≤ μ.E (fun x => (q x).E (fun b => g b.val)) :=
        μ.E_mono fun x _ => (q x).E_mono fun b _ => hg' (V x) (hv x) (r x) (hr x) b
      _ = _ := hq g
      _ ≤ _ := p.E_mono fun a _ => hg a
  simp only [potential,E_add]
  exact add_le_add (E_log_le μ (Z_pos _ _ _) (fun _ => Z_pos _ _ _) hm)
    (μ.E_le_of_forall_le fun x _ => fee_push_le ((r x).comp φ) w N T he)

end LogRank.Dyadic
