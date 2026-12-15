module
public import LogRank.Flat.Rank

/-!
# Exact propagation of local sign constraints

Use the cubes of the maximum norm. A translate span indexed by such a
cube either grows in dimension on the next enlargement or is already
stable under all translations. This also works in dimension zero.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Module Submodule
open scoped Classical

variable {ι : Type} {r : ℕ}

def bounded (z : ι → ℤ) (k : ℕ) : Prop :=
  ∀ i, -(k:ℤ) ≤ z i ∧ z i ≤ k

lemma bounded.mono {z : ι → ℤ} {k l : ℕ} (h : bounded z k) (hl : k ≤ l) : bounded z l :=
  fun i => by have := h i; omega

lemma bounded.add {z w : ι → ℤ} {k l : ℕ} (hz : bounded z k) (hw : bounded w l) :
    bounded (z+w) (k+l) := fun i => by
  simp only [Pi.add_apply]
  have := hz i
  have := hw i
  omega

lemma bounded.split {z : ι → ℤ} {k : ℕ} (hz : bounded z (k+1)) :
    ∃ u v, bounded u k ∧ bounded v 1 ∧ z = u+v := by
  let u (i : ι) := min (k:ℤ) (max (-(k:ℤ)) (z i))
  refine ⟨u,z-u,?_,?_,by abel⟩
  · intro i
    unfold u
    omega
  · intro i
    have := hz i
    simp only [Pi.sub_apply,u]
    omega

lemma bounded.exists_bound [Fintype ι] (z : ι → ℤ) : ∃ k, bounded z k := by
  refine ⟨∑ i, (z i).natAbs, fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

lemma plateau {u : ℕ → ℕ} (h : ∀ k, u k ≤ r) : ∃ k ≤ r, u (k+1) ≤ u k := by
  by_contra! hn
  have step (k : ℕ) (hk : k ≤ r+1) : k ≤ u k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hn k (by omega)))
  exact (Nat.not_succ_le_self _) ((step (r+1) le_rfl).trans (h _))

variable {f : (ι → ℤ) → ℝ}

def localHull (f : (ι → ℤ) → ℝ) (k : ℕ) : Submodule ℝ ((ι → ℤ) → ℝ) :=
  span ℝ (translate f '' {z | bounded z k})

lemma localHull_mono (f : (ι → ℤ) → ℝ) : Monotone (localHull f) :=
  fun _ _ h => span_mono (Set.image_mono fun _ hz => bounded.mono hz h)

lemma localHull_le (f : (ι → ℤ) → ℝ) (k : ℕ) : localHull f k ≤ hull f :=
  span_mono (Set.image_subset_range _ _)

lemma RankLE.stable (h : RankLE f r) :
    ∃ k ≤ r, localHull f k = localHull f (k+1) := by
  let := h.1
  obtain ⟨k,hk,hd⟩ := plateau (r := r) (u := fun k => finrank ℝ (localHull f k))
    (fun k => (Submodule.finrank_mono (localHull_le f k)).trans h.2)
  let := Module.Finite.of_injective (inclusion (localHull_le f (k+1)))
    (inclusion_injective _)
  have hl := localHull_mono f (Nat.le_succ k)
  exact ⟨k,hk,eq_of_le_of_finrank_eq hl (le_antisymm (Submodule.finrank_mono hl) hd)⟩

lemma stable_step {k : ℕ} (h : localHull f k = localHull f (k+1)) {v : ι → ℤ}
    (hv : bounded v 1) {u : ι → ℤ} (hu : translate f u ∈ localHull f k) :
    translate f (u+v) ∈ localHull f k := by
  let T := LinearMap.funLeft ℝ ℝ (fun z => v+z)
  have ht (w : ι → ℤ) : T (translate f w) = translate f (w+v) :=
    funext fun z => congrArg f (add_assoc w v z).symm
  have hh : localHull f k ≤ comap T (localHull f k) := by
    apply span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    rw [SetLike.mem_coe, mem_comap, ht, h]
    exact subset_span ⟨w+v,bounded.add hw hv,rfl⟩
  rw [← ht]
  exact hh hu

lemma stable_all [Fintype ι] {k : ℕ} (h : localHull f k = localHull f (k+1)) (z : ι → ℤ) :
    translate f z ∈ localHull f k := by
  obtain ⟨n,hn⟩ := bounded.exists_bound z
  induction n generalizing z with
  | zero => exact subset_span ⟨z,hn.mono (Nat.zero_le _),rfl⟩
  | succ _ ih =>
    obtain ⟨u,v,hu,hv,rfl⟩ := hn.split
    exact stable_step h hv (ih u hu)

theorem RankLE.zero_of_bounded [Fintype ι] (h : RankLE f r)
    (h0 : ∀ z, bounded z r → f z = 0) (z : ι → ℤ) : f z = 0 := by
  obtain ⟨k,hk,he⟩ := h.stable
  let T := LinearMap.proj (R := ℝ) (φ := fun _ : ι → ℤ => ℝ) 0
  have hh : localHull f k ≤ T.ker := by
    apply span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change f (w+0) = 0
    rw [add_zero]
    exact h0 w (bounded.mono hw hk)
  have heq : f (z+0) = 0 := hh (stable_all he z)
  rwa [add_zero] at heq

theorem RankLE.signs [Fintype ι] (h : RankLE f r)
    (h0 : ∀ z, bounded z (r^2+1) → f z = 1 ∨ f z = -1) (z : ι → ℤ) :
    f z = 1 ∨ f z = -1 :=
  sq_eq_one_iff.mp (sub_eq_zero.mp
    (h.square.zero_of_bounded (fun w hw => sub_eq_zero.mpr (sq_eq_one_iff.mpr (h0 w hw))) z))

end LogRank.Flat
