module
public import LogRank.Flat.Period
public import LogRank.Flat.Representation
public import LogRank.Fourier

/-!
# Exact flat extension on the interior

The sign test uses a cube in the *sumset* of the trimmed boxes. The
stronger form below needs only a linear margin in rank at each end
and admits unequal contributions to the width of this cube.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module LogRank.Flat.Frame
open scoped Classical

variable {ι : Type} [Fintype ι] {n m : ι → ℕ} {f : (ι → ℤ) → Bool} {t r : ℕ}

lemma Stable.coefficient (h : Stable n m f t)
    (hn : ∀ i, 2*(t+1) < n i) (hm : ∀ i, 2*(t+1) < m i) :
    ∃ F : (ι → ℤ) → ℝ, RankLE F (trimmed n m f t).rank ∧
      ∀ x : Frame n (t+1), ∀ y : Frame m (t+1), F (x.p+y.p) = sign (f (x.p+y.p)) := by
  let A := trimmed n m f t
  obtain ⟨T,hx,hy⟩ := h.representation
  obtain ⟨a,ha⟩ := corner hn
  obtain ⟨b,hb⟩ := corner hm
  let u := row A a.here
  let ℓ := col A b.here
  have hr (x : Frame n (t+1)) : act T (x.p - a.p) u = row A x.here := by
    apply from_corner ha (fun x => act T (x.p - a.p) u = row A x.here) _ _ x
    · rw [sub_self,act_zero]
    · intro y z i he ih
      rw [show z.p - a.p = unit i + (y.p - a.p) from by rw [he]; abel,
        act_add,ih,hx,up_here i he]
  have hc (y : Frame m (t+1)) : ∀ v, ℓ (act T (y.p - b.p) v) = col A y.here v := by
    apply from_corner hb (fun y => ∀ v, ℓ (act T (y.p - b.p) v) = col A y.here v) _ _ y
    · intro v
      rw [sub_self,act_zero]
    · intro y z i he ih v
      rw [show z.p - b.p = (y.p - b.p) + unit i from by rw [he]; abel,
        act_add,ih,hy,up_here i he]
  have hrank := (coefficient_rank T u ℓ).offset (-(a.p+b.p))
  rw [finrank_rows] at hrank
  refine ⟨_,hrank,fun x y => ?_⟩
  change ℓ (act T (-(a.p+b.p)+(x.p+y.p)) u) = _
  rw [show -(a.p+b.p)+(x.p+y.p) = (y.p-b.p)+(x.p-a.p) by abel,act_add,hr,hc,row_col]
  rfl

omit [Fintype ι] in
lemma in_sumset {z : ι → ℤ} (hn : ∀ i, 2*t < n i) (hm : ∀ i, 2*t < m i)
    (hz : ∀ i, 2*(t:ℤ) ≤ z i ∧ z i + 2*t + 2 ≤ (n i:ℤ) + m i) :
    ∃ x : Frame n t, ∃ y : Frame m t, z = x.p + y.p := by
  let u (i : ι) := min ((n i:ℤ) - t - 1) (z i - t)
  obtain ⟨x,hx⟩ := exists_p (n := n) (t := t) u (by
    intro i
    unfold u
    have := hn i
    have := hz i
    omega)
  obtain ⟨y,hy⟩ := exists_p (n := m) (t := t) (z-u) (by
    intro i
    simp only [Pi.sub_apply,u]
    have := hm i
    have := hz i
    omega)
  exact ⟨x,y,by rw [hx,hy]; abel⟩

lemma all_signs {F : (ι → ℤ) → ℝ} (h : RankLE F r)
    (hn : ∀ i, 2*t < n i) (hm : ∀ i, 2*t < m i)
    (hs : ∀ i, 4*t + 2*(r^2+1) + 2 ≤ n i + m i)
    (he : ∀ x : Frame n t, ∀ y : Frame m t, F (x.p+y.p) = sign (f (x.p+y.p))) (z : ι → ℤ) :
    F z = 1 ∨ F z = -1 := by
  let c (_ : ι) : ℤ := 2*t + ((r^2+1:ℕ):ℤ)
  have hl (u : ι → ℤ) (hu : bounded u (r^2+1)) :
      translate F c u = 1 ∨ translate F c u = -1 := by
    obtain ⟨x,y,hxy⟩ := in_sumset (z := c+u) hn hm (by
      intro i
      simp only [Pi.add_apply,c]
      have := hs i
      have := hu i
      omega)
    change F (c+u) = 1 ∨ F (c+u) = -1
    rw [hxy,he]
    exact sq_eq_one_iff.mp (sign_sq _)
  have hz := (h.offset c).signs hl (z-c)
  change F (c+(z-c)) = 1 ∨ F (c+(z-c)) = -1 at hz
  rwa [add_sub_cancel] at hz

/-- Exact rank-preserving extension at the smaller margin 2r+1.
The side lengths need only leave enough width in their sum. -/
theorem extension_sharp (hr : (matrix n m f).rank ≤ r)
    (hn : ∀ i, 2*(2*r+1) < n i) (hm : ∀ i, 2*(2*r+1) < m i)
    (hs : ∀ i, 4*(2*r+1) + 2*(r^2+1) + 2 ≤ n i + m i) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (φ : (ι → ℤ) →+ G) (g : G → Bool),
      Fintype.card G ≤ 2^r ∧ (additionMatrix g).rank ≤ r ∧
        ∀ x : Box n, inside (2*r+1) x → ∀ y : Box m, inside (2*r+1) y →
          g (φ (point x + point y)) = f (point x + point y) := by
  obtain ⟨t,ht,hts⟩ := exists_stable hr
  have hn' (i) : 2*(t+1) < n i := by have := hn i; omega
  have hm' (i) : 2*(t+1) < m i := by have := hm i; omega
  obtain ⟨F,hF,he⟩ := hts.coefficient hn' hm'
  have hR : RankLE F r := ⟨hF.1,hF.2.trans ((trimmed_le _ _ _ _).trans hr)⟩
  have ha := all_signs hR hn' hm' (fun i => by have := hs i; omega) he
  obtain ⟨G,add,fin,φ,g,hg,hq,hφ⟩ := hR.finite_quotient ha
  refine ⟨G,add,fin,φ,g,hg,hq,fun x hx y hy => sign_injective ?_⟩
  rw [hφ]
  exact he ⟨x,hx.mono (by omega)⟩ ⟨y,hy.mono (by omega)⟩

theorem interior_extension : InteriorExtension := by
  intro ι _ n m f r hr hl
  have hwidth (i) := hl i
  have hs : 2*r+1 ≤ 4*(r+1)^2 := by nlinarith
  obtain ⟨G,add,fin,φ,g,hg,hq,hφ⟩ := extension_sharp hr
    (fun i => by nlinarith [(hwidth i).1]) (fun i => by nlinarith [(hwidth i).2])
    (fun i => by nlinarith [(hwidth i).1,(hwidth i).2])
  exact ⟨G,add,fin,φ,g,hg,hq,fun x hx y hy => hφ x (hx.mono hs) y (hy.mono hs)⟩

end LogRank.Flat
