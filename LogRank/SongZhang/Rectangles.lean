module
public import LogRank.SongZhang.Iteration

/-! From simultaneously controlled singular coordinates to product-measure rectangles. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι] [DecidableEq ι]

omit [Fintype X] [Fintype Y] [DecidableEq ι] in
lemma swap_points (σ : ι → ℝ) (u : X → ι → ℝ) (v : Y → ι → ℝ) (x : X) (y : Y) :
    point σ v y ⬝ᵥ u x = point σ u x ⬝ᵥ v y := by
  rw [dotProduct,dotProduct]
  exact sum_congr rfl fun i _ => by unfold point; ring

lemma make_engine (ho : Overlap) (s : System X Y ι) (r : Scale) (b : Budget r)
    [DecidableEq X] (he : b.C = ho.choose) (hd : s.d ≤ r.n) :
    Nonempty (Engine s r b) := by
  have e := ho.choose_spec.2 s.geometry.z s.geometry.J r.t s.hd (by linarith [r.t_min])
    (s.geometry.transport r.t_min)
  rw [← he] at e
  obtain ⟨F,hf,hg⟩ := e
  exact ⟨⟨hd,F,hf,hg⟩⟩

lemma side_rect (ho : Overlap) (hl : Last) (r : Scale) (b : Budget r)
    (he : b.C = ho.choose) (μ : Law X) (ν : Law Y)
    (u : X → ι → ℝ) (v : Y → ι → ℝ) (σ : ι → ℝ)
    (hd : 0 < Fintype.card ι) (hn : (Fintype.card ι:ℝ) ≤ r.n)
    (hσ : ∀ i, 0 < σ i) (hs : ∑ i, (σ i)^2 = 1)
    (hu : White μ u) (hv : White ν v)
    (hsg : ∀ x y, (point σ u x ⬝ᵥ v y)^2 = 1) (h : Side μ u σ (4*r.w)) :
    ∃ (A : X → Prop) (B : Y → Prop) (c : ℝ),
      (∀ x y, A x → B y → point σ u x ⬝ᵥ v y = c) ∧
      exp (-(b.coefficient * r.n^(1/3:ℝ) * r.L^7)) ≤ μ.prob A * ν.prob B := by
  obtain ⟨Q,hQ⟩ := h
  let s : System X Y ι := ⟨μ,ν,u,v,σ,Q,hd,hσ,hs,hu,hv,hsg⟩
  obtain ⟨a⟩ := make_engine ho s r b he hn
  exact a.finish hl hQ

theorem rectangles_of (hm : Mixed) (ho : Overlap) (hl : Last) : Rectangles := by
  let C := ho.choose
  have hC : 1 ≤ C := ho.choose_spec.1
  refine ⟨10^16*C^3,by linarith [one_le_pow₀ hC (n := 3)],⌈10^18 + 10^6*C⌉₊,?_⟩
  intro n hn X Y ι _ _ _ _ μ ν u v σ k hd hd' hσ hs hu hv hq hr hsg
  have ht := (Nat.le_ceil (10^18+10^6*C)).trans (Nat.cast_le.mpr hn)
  let r : Scale := ⟨n,by linarith⟩
  let b : Budget r := ⟨C,hC,by change 10^6*C ≤ (n:ℝ); linarith⟩
  have hd'' : (Fintype.card ι:ℝ) ≤ r.n := Nat.cast_le.mpr hd'
  have hV : 1 ≤ 4*r.w := by linarith [r.w_one]
  rcases hm μ ν u v σ hd hV hσ hs hu hv hq hr hsg with h|h
  · exact side_rect ho hl r b rfl μ ν u v σ hd hd'' hσ hs hu hv hsg h
  have hs' (y x) : (point σ v y ⬝ᵥ u x)^2 = 1 := by
    rw [swap_points,hsg]
  obtain ⟨B,A,c,h₁,h₂⟩ := side_rect ho hl r b rfl ν μ v u σ hd hd'' hσ hs hv hu hs' h
  refine ⟨A,B,c,fun x y ax by' => ?_,?_⟩
  · rw [← swap_points]
    exact h₁ _ _ by' ax
  rw [mul_comm (μ.prob A)]
  exact h₂

end LogRank.SongZhang.Gram
