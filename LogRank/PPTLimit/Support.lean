module
public import LogRank.PPTLimit.Smooth

/-!
# Restricting labels to the support and extending a coupling by zero
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Limit
open Entropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X I : Type} [Fintype X] [Fintype I] (μ : Law X)

abbrev Support (μ : Law X) := {x : X // 0 < μ x}

lemma sum_support {A : Type} [AddCommMonoid A] (f : X → A) (hf : ∀ x, μ x = 0 → f x = 0) :
    ∑ x : Support μ, f x.val = ∑ x, f x := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun x => 0 < μ x) f
  have h0 : ∑ x : {x : X // ¬ 0 < μ x}, f x.val = 0 :=
    sum_eq_zero (fun x _ => hf _ (le_antisymm (not_lt.mp x.property) (μ.nn _)))
  rwa [h0,add_zero] at h

def restricted : Law (Support μ) where
  mass x := μ x.val
  nn _ := μ.nn _
  total := (sum_support μ μ (fun _ h => h)).trans μ.total

lemma restricted_E (f : X → ℝ) :
    (restricted μ).E (fun x => f x.val) = μ.E f :=
  sum_support μ (fun x => μ x*f x) (fun x h => by rw [h,zero_mul])

lemma restricted_mean (ρ : X → State I) :
    mean (restricted μ) (fun x => ρ x.val) = mean μ ρ :=
  state_eq (sum_support μ (fun x => μ x • (ρ x).A) (fun _ h => by rw [h,zero_smul]))

lemma restricted_holevo [DecidableEq I] (ρ : X → State I) :
    holevo (restricted μ) (fun x => ρ x.val) = holevo μ ρ := by
  rw [holevo,holevo,restricted_mean,restricted_E μ (fun x => (ρ x).H)]

variable (p : Law (Support μ × Support μ))

def fill (x y : X) :=
  if hx : 0 < μ x then if hy : 0 < μ y then p (⟨x,hx⟩,⟨y,hy⟩) else 0 else 0

lemma fill_nn (x y : X) : 0 ≤ fill μ p x y := by
  unfold fill
  split
  · split
    · exact p.nn _
    · exact le_rfl
  exact le_rfl

lemma fill_zero_l {x : X} (h : μ x = 0) (y : X) : fill μ p x y = 0 := by simp [fill,h]
lemma fill_zero_r {y : X} (h : μ y = 0) (x : X) : fill μ p x y = 0 := by simp [fill,h]
lemma fill_value (x y : Support μ) : fill μ p x.val y.val = p (x,y) := by
  simp [fill,x.property,y.property]

lemma fill_sum (f : X × X → ℝ → ℝ) :
    ∑ z : X × X, fill μ p z.1 z.2 * f z (fill μ p z.1 z.2) =
      p.E (fun t => f (t.1.val,t.2.val) (p t)) := by
  rw [Law.E,Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [← sum_support μ _ (by
    intro x hx
    exact sum_eq_zero (fun y _ => by simp only [fill_zero_l μ p hx,zero_mul]))]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_support μ _ (by intro y hy; rw [fill_zero_r μ p hy,zero_mul])]
  exact sum_congr rfl fun y _ => by rw [fill_value]

def expand : Law (X × X) where
  mass z := fill μ p z.1 z.2
  nn _ := fill_nn _ _ _ _
  total := by
    simpa using (fill_sum μ p (fun _ _ => 1)).trans (p.E_const 1)

lemma expand_E (f : X × X → ℝ) :
    (expand μ p).E f = p.E (fun z => f (z.1.val,z.2.val)) :=
  fill_sum μ p (fun z _ => f z)

lemma expand_info : info μ (expand μ p) = info (restricted μ) p :=
  fill_sum μ p (fun z b => log b - log (μ z.1*μ z.2))

lemma expand_coupling (hp : Coupling (restricted μ) p) : Coupling μ (expand μ p) := by
  have hr (x : X) : ∑ y, fill μ p x y = μ x := by
    by_cases hx : 0 < μ x
    · let z : Support μ := ⟨x,hx⟩
      rw [← sum_support μ _ (fun _ hy => fill_zero_r μ p hy x)]
      exact (sum_congr rfl (fun y _ => fill_value μ p z y)).trans (hp.1 z)
    have hz := le_antisymm (not_lt.mp hx) (μ.nn x)
    simp only [fill_zero_l μ p hz,Finset.sum_const_zero,hz]
  have hs (x y : X) : fill μ p x y = fill μ p y x := by
    unfold fill
    split_ifs
    · exact hp.2.2 _ _
    all_goals rfl
  refine ⟨hr,fun y => ?_,hs⟩
  exact (sum_congr rfl (fun x _ => hs x y)).trans (hr y)

end LogRank.PPT.Limit

