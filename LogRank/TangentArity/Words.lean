module
public import LogRank.TangentArity.Circle
public import LogRank.ScaleFock.Match

/-! Orbital computation of moments over a finite phase alphabet. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law

open scoped Classical Matrix ComplexConjugate

open ScaleFock

variable {Ω A I : Type} [Fintype Ω] [Fintype A] [Fintype I]
  [DecidableEq A] [DecidableEq I] {N : ℕ} {s : Site Ω}

def word (x : I → ℂ) (a : A → I) : ℂ := ∏ i, x (a i)

def poly (f : (A → I) → ℂ) (x : I → ℂ) : ℂ := ∑ a, f a * word x a

def Symmetric (f : (A → I) → ℂ) : Prop := ∀ a (σ : Equiv.Perm A), f (a ∘ σ) = f a

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
lemma word_perm (x : I → ℂ) (a : A → I) (σ : Equiv.Perm A) :
    word x (a ∘ σ) = word x a :=
  Equiv.prod_comp σ (fun i => x (a i))

omit [DecidableEq I] [DecidableEq A] in
lemma word_counts (x : I → ℂ) (a : A → I) :
    word x a = ∏ i, x i ^ counts a i := by
  rw [word,← Fintype.prod_fiberwise a]
  refine prod_congr rfl fun i _ => ?_
  rw [counts_apply,← card_univ,← prod_const]
  exact prod_congr rfl fun j _ => congrArg x j.property

lemma meanC_product (p : Law Ω) (f : I → Ω → ℂ) :
    meanC (p.samples I) (fun x => ∏ i, f i (x i)) = ∏ i, meanC p (f i) := by
  simp only [meanC,samples_apply,Complex.ofReal_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i x => (p x:ℂ) * f i x)]

omit [Fintype I] [DecidableEq A] [DecidableEq I] in
lemma counts_bound (a : A → I) (i : I) : counts a i ≤ Fintype.card A := by
  rw [counts_apply]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

omit [DecidableEq A] in
lemma orthogonal_words (hc : Circular s N) (hN : Fintype.card A ≤ N) (a b : A → I) :
    meanC (s.u.samples I) (fun x => word (s.v ∘ x) a * star (word (s.v ∘ x) b)) =
      if counts a = counts b then 1 else 0 := by
  simp_rw [word_counts,Function.comp_apply,star_prod,← prod_mul_distrib]
  rw [meanC_product s.u (fun i z => s.v z ^ counts a i * star (s.v z ^ counts b i))]
  simp_rw [fun i => hc _ _ ((counts_bound a i).trans hN) ((counts_bound b i).trans hN)]
  rw [prod_boole]
  simp only [mem_univ,forall_true_left,Finsupp.ext_iff]

lemma orbit_eq (a : A → I) :
    univ.filter (fun b : A → I => counts a = counts b) =
      univ.image (fun σ : Equiv.Perm A => a ∘ σ) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,mem_image]
  constructor
  · intro h
    let e (i : I) : Fiber b i ≃ Fiber a i :=
      Fintype.equivOfCardEq (by
        have he := (counts_apply b i).symm.trans ((congrFun (congrArg DFunLike.coe h) i).symm.trans
          (counts_apply a i))
        simpa only [Fintype.card_subtype,Fiber] using he)
    let σ := (matchEquiv b a).symm e
    exact ⟨σ.val,(funext σ.property).symm⟩
  · rintro ⟨σ,rfl⟩
    exact (counts_comp a σ).symm

def weight (a : A → I) : ℝ := (univ.filter (fun b : A → I => counts a = counts b)).card

lemma weight_le (a : A → I) :
    weight a ≤ ((Fintype.card A).factorial:ℝ) := by
  unfold weight
  rw [orbit_eq,← Fintype.card_perm (α := A),← card_univ]
  exact_mod_cast card_image_le

lemma weight_eq (a : A → I) (h : Function.Injective a) :
    weight a = ((Fintype.card A).factorial:ℝ) := by
  have hi : Function.Injective (fun σ : Equiv.Perm A => a ∘ σ) := by
    intro x y he
    exact Equiv.ext (fun i => h (congrFun he i))
  unfold weight
  rw [orbit_eq,card_image_of_injective _ hi,card_univ,Fintype.card_perm]

omit [DecidableEq I] in
lemma expansion (p : Law Ω) (g : Ω → I → ℂ) (f : (A → I) → ℂ) :
    (p.E (fun x => ‖poly f (g x)‖^2) : ℂ) =
      ∑ a, ∑ b, f a * star (f b) *
        meanC p (fun x => word (g x) a * star (word (g x) b)) := by
  rw [← meanC_lift]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,poly,map_sum,map_mul,
    sum_mul,mul_sum]
  rw [meanC_sum,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [meanC_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← meanC_mul_left]
  exact meanC_congr fun _ _ => by simp only [Complex.star_def]; ring

theorem exact_moment (hc : Circular s N) (hN : Fintype.card A ≤ N)
    {f : (A → I) → ℂ} (hf : Symmetric f) :
    (s.u.samples I).E (fun x => ‖poly f (s.v ∘ x)‖^2) = ∑ a, weight a * ‖f a‖^2 := by
  apply Complex.ofReal_injective
  rw [expansion,Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [orthogonal_words hc hN,mul_ite,mul_one,mul_zero,← sum_filter]
  have he : ∀ b ∈ univ.filter (fun b : A → I => counts a = counts b),
      f a * star (f b) = ((‖f a‖^2:ℝ):ℂ) := by
    rw [orbit_eq]
    intro b hb
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hb
    rw [hf a σ,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,weight,Complex.ofReal_mul,Complex.ofReal_natCast]

end LogRank.TangentArity.Transport

