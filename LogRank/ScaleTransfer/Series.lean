module

public import LogRank.ScaleTransfer.Complex

/-!
# First and second variations of a finite polynomial

A continuous remainder after degree two suffices. The parameter is real
and the coefficients are complex.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

open Filter Topology

def Expansion (f : ℝ → ℂ) (a b c : ℂ) : Prop :=
  ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t : ℝ, f t = a + t * (b + t * (c + t * g t))

namespace Expansion
variable {f g : ℝ → ℂ} {a b c d e k : ℂ}

lemma constant (a : ℂ) : Expansion (fun _ => a) a 0 0 :=
  ⟨fun _ => 0, continuous_const, fun _ => by simp⟩

lemma quadratic (a b c : ℂ) :
    Expansion (fun t : ℝ => a + t * b + (t:ℂ)^2 * c) a b c :=
  ⟨fun _ => 0, continuous_const, fun _ => by ring⟩

lemma add (h : Expansion f a b c) (l : Expansion g d e k) :
    Expansion (fun t => f t + g t) (a+d) (b+e) (c+k) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := l
  exact ⟨_,hp.add hq,fun t => by simp only [hf,hg,Pi.add_apply]; ring⟩

lemma mul (h : Expansion f a b c) (l : Expansion g d e k) :
    Expansion (fun t => f t * g t) (a*d) (b*d+a*e) (c*d+b*e+a*k) := by
  obtain ⟨p,hp,hf⟩ := h
  obtain ⟨q,hq,hg⟩ := l
  refine ⟨fun t => p t * (d+t*(e+t*(k+t*q t))) + (a+t*(b+t*c))*q t +
    b*k + c*e + t*c*k, by fun_prop, fun t => ?_⟩
  simp only [hf,hg]
  ring

lemma scale (r : ℂ) (h : Expansion f a b c) :
    Expansion (fun t => r * f t) (r*a) (r*b) (r*c) := by
  simpa only [zero_mul,zero_add] using (constant r).mul h

lemma sum {I : Type} (s : Finset I) (f : I → ℝ → ℂ) (a b c : I → ℂ)
    (h : ∀ i, Expansion (f i) (a i) (b i) (c i)) :
    Expansion (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, a i) (∑ i ∈ s, b i) (∑ i ∈ s, c i) := by
  induction s using Finset.induction_on with
  | empty => simpa using constant 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

lemma pow (a b c : ℂ) (n : ℕ) :
    Expansion (fun t : ℝ => (a + t * b + (t:ℂ)^2 * c)^(n+2)) (a^(n+2))
      ((n+2:ℂ)*a^(n+1)*b) ((n+2:ℂ)*a^(n+1)*c + ((n+2:ℂ)*(n+1)/2)*a^n*b^2) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero,zero_add,pow_zero,pow_one,sq] using
      (show Expansion (fun t : ℝ => (a + t * b + (t:ℂ)^2 * c)^2)
        (a^2) (2*a*b) (2*a*c + 2*(1:ℂ)/2*1*b^2) by
        convert (quadratic a b c).mul (quadratic a b c) using 1
        · funext t
          exact sq _
        all_goals ring)
  | succ n ih =>
    convert ih.mul (quadratic a b c) using 1
    · funext t
      exact pow_succ _ _
    all_goals push_cast; ring

lemma real_value (h : Expansion f a b c) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t : ℝ, (f t).re = a.re + t * (b.re + t * (c.re + t*g t)) := by
  obtain ⟨p,hp,hf⟩ := h
  refine ⟨fun t => (p t).re,by fun_prop,fun t => ?_⟩
  simp only [hf, Complex.add_re, Complex.re_ofReal_mul]

lemma first (h : Expansion f a b c)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, (f t).re ≤ a.re) : b.re ≤ 0 := by
  obtain ⟨p,hp,hf⟩ := h.real_value
  let g := fun t : ℝ => b.re + t * (c.re + t*p t)
  have ht : Tendsto g (𝓝[>] 0) (𝓝 b.re) := by
    have hh : Continuous g := by unfold g; fun_prop
    simpa [g] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto ht ?_
  filter_upwards [hmax,self_mem_nhdsWithin] with t hb hx
  have hu : 0 < t := hx
  rw [hf, add_le_iff_nonpos_right] at hb
  exact nonpos_of_mul_nonpos_right hb hu

lemma second (h : Expansion f a b c) (hb : b.re = 0)
    (hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, (f t).re ≤ a.re) : c.re ≤ 0 := by
  obtain ⟨p,hp,hf⟩ := h.real_value
  let g := fun t : ℝ => c.re + t*p t
  have ht : Tendsto g (𝓝[>] 0) (𝓝 c.re) := by
    have hh : Continuous g := by unfold g; fun_prop
    simpa [g] using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine le_of_tendsto ht ?_
  filter_upwards [hmax,self_mem_nhdsWithin] with t he hx
  have hu : 0 < t := hx
  rw [hf, hb,zero_add,add_le_iff_nonpos_right] at he
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right he hu) hu

end Expansion
end LogRank.ScaleTransfer.Coord
