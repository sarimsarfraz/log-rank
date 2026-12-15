module
public import LogRank.OrderedSphere.Affine

/-!
# Rigidity of cospherical markers

On inputs agreeing on a marker, subtract the equal-radius conditions
on its relative records. The difference of the two shifted centers is
orthogonal to all records. Maximality of the tuple propagates that
orthogonality to every displacement from the marker. With two markers
the discrepancy between the displacements is orthogonal to itself.
No circumcenter needs to be computed or chosen continuously.
-/
@[expose] public section
noncomputable section
namespace LogRank.Ordered.Sphere
open Finset
open scoped Classical RealInnerProductSpace

variable {X Y : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : ℕ → X → Y → E} {m d k i j l r : ℕ} {S : Finset X} {T : Finset Y}
  {x x' : X} {y : Y}

/-- A relation known on a full record holds at every time in the interval. -/
lemma propagate {τ : Times l r k} (hq : ¬ Event (affine E) s (k+1) l r x y)
    (hh : affine E k (record s i τ x y)) (hj : j ∈ Icc l r)
    (u : E) (hu : ∀ a, ⟪u, record s i τ x y a⟫ = 0) :
    ⟪u, delta s i j x y⟫ = 0 := by
  let V := fun a => lift (record s i τ x y a)
  let p : Probe E := ⟨innerₗ E u,0⟩
  let L : (Probe E → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj p
  have hV : Submodule.span ℝ (Set.range V) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply LinearMap.mem_ker.mpr
    change ⟪u, record s i τ x y a⟫ + 0 = 0
    rw [hu,add_zero]
  by_contra h
  have hn : lift (delta s i j x y) ∉ Submodule.span ℝ (Set.range V) := by
    intro hmem
    have ht := LinearMap.mem_ker.mp (hV hmem)
    change ⟪u, delta s i j x y⟫ + 0 = 0 at ht
    exact h (by simpa using ht)
  let σ : Times l r (k+1) := Fin.cons ⟨j,hj⟩ τ
  apply hq
  refine ⟨σ,?_⟩
  rw [← shift _ (s i x y),independent]
  have he : (fun a => lift (s (σ a) x y - s i x y)) =
      (Fin.cons (lift (delta s i j x y)) V : Fin (k+1) → Probe E → ℝ) := by
    funext a
    cases a using Fin.cases <;> rfl
  rw [he]
  exact ((independent _).mp hh).finCons hn

lemma equal_radii {u v h : E} (hu : ‖u+h‖ = ‖u‖) (hv : ‖v+h‖ = ‖v‖) :
    ⟪u-v,h⟫ = 0 := by
  have ha := norm_add_sq_real u h
  have hb := norm_add_sq_real v h
  rw [hu] at ha
  rw [hv] at hb
  rw [inner_sub_left]
  linarith

lemma marker_orthogonal (hr : r ≤ m) (hq : Quiet (affine E) s (k+1) l r S T)
    (hi : Marker (affine E) s k l r i S T) (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T)
    {o o' : E} {a b : ℝ}
    (ho : ∀ t ≤ m, ‖s t x y - o‖ = a) (ho' : ∀ t ≤ m, ‖s t x' y - o'‖ = b)
    {z : X} (hz : z ∈ S) (hj : j ∈ Icc l r) :
    ⟪(s i x y - o) - (s i x' y - o'), delta s i j z y⟫ = 0 := by
  obtain ⟨hi,τ,⟨v,hv⟩,hw⟩ := hi
  have him := (mem_Icc.mp hi).2.trans hr
  apply propagate (hq z hz y hy) (hw z hz y hy) hj
  intro t
  have htm := (mem_Icc.mp (τ t).property).2.trans hr
  apply equal_radii
  · rw [hv z hz y hy,← hv x hx y hy]
    change ‖s i x y - o + (s (τ t) x y - s i x y)‖ = _
    rw [show s i x y - o + (s (τ t) x y - s i x y) = s (τ t) x y - o by abel,
      ho _ htm,ho _ him]
  rw [hv z hz y hy,← hv x' hx' y hy]
  change ‖s i x' y - o' + (s (τ t) x' y - s i x' y)‖ = _
  rw [show s i x' y - o' + (s (τ t) x' y - s i x' y) = s (τ t) x' y - o' by abel,
    ho' _ htm,ho' _ him]

theorem unique (hc : Cospherical s m) (hr : r ≤ m)
    (hq : Quiet (affine E) s (k+1) l r S T)
    (hi : Marker (affine E) s k l r i S T) (hj : Marker (affine E) s k l r j S T)
    (hx : x ∈ S) (hx' : x' ∈ S) (hy : y ∈ T) :
    delta s i j x y = delta s i j x' y := by
  obtain ⟨o,a,ho⟩ := hc x y
  obtain ⟨o',b,ho'⟩ := hc x' y
  let u := (s i x y - o) - (s i x' y - o')
  let v := (s j x y - o) - (s j x' y - o')
  have hi' {z} (hz : z ∈ S) : ⟪u, delta s i j z y⟫ = 0 :=
    marker_orthogonal hr hq hi hx hx' hy ho ho' hz hj.1
  have hj' {z} (hz : z ∈ S) : ⟪v, delta s i j z y⟫ = 0 := by
    have he : delta s i j z y = -(delta s j i z y) := (neg_sub _ _).symm
    rw [he,inner_neg_right]
    exact neg_eq_zero.mpr (marker_orthogonal hr hq hj hx hx' hy ho ho' hz hi.1)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have he : delta s i j x y - delta s i j x' y = v-u := by
    unfold delta v u
    abel
  rw [inner_sub_right,he,inner_sub_left v u,inner_sub_left v u,
    hi' hx,hi' hx',hj' hx,hj' hx',sub_self]

theorem alignment (hc : Cospherical s m) : Alignment (affine E) s m d := by
  intro k _ _ l r _ hr S T hq i j hi hj
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    exact ⟨delta s i j x,fun z hz _ hy => unique hc hr hq hi hj hz hx hy⟩
  exact ⟨0,fun z hz => (h ⟨z,hz⟩).elim⟩

end LogRank.Ordered.Sphere
