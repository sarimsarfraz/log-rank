module
public import LogRank.IteratedTrace.Spec
public import LogRank.Trace.Eliminate

/-! Restrictions of function spaces, trace kernels and dimension bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

def clip (S : Finset X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f x := if x ∈ S then f x else 0
  map_add' f g := by funext x; by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c f := by funext x; by_cases hx : x ∈ S <;> simp [hx]

lemma clip_apply (S : Finset X) (f : X → ℝ) (x : X) :
    clip S f x = if x ∈ S then f x else 0 := rfl

def rows (V : Space X) (S : Finset X) : Space X := V.map (clip S)
def dim (V : Space X) (S : Finset X) := finrank ℝ (rows V S)
def Fits (V : Space X) (S : Finset X) (f : X → ℝ) := clip S f ∈ rows V S

lemma clip_clip (ha : A ⊆ S) (f : X → ℝ) : clip A (clip S f) = clip A f := by
  funext x
  by_cases h : x ∈ A
  · simp [clip_apply,h,ha h]
  simp [clip_apply,h]

lemma rows_rows (V : Space X) (ha : A ⊆ S) : rows (rows V S) A = rows V A := by
  ext f
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨g,hg,(clip_clip ha g).symm⟩
  rintro ⟨g,hg,rfl⟩
  exact ⟨_,⟨g,hg,rfl⟩,clip_clip ha g⟩

lemma fits (hf : f ∈ V) (S : Finset X) : Fits V S f := ⟨f,hf,rfl⟩

lemma Fits.restrict (hf : Fits V S f) (ha : A ⊆ S) : Fits V A f := by
  unfold Fits
  rw [← rows_rows V ha]
  exact ⟨clip S f,hf,clip_clip ha f⟩

lemma Fits.congr (hf : Fits V S f) (he : ∀ x ∈ S, f x = g x) : Fits V S g := by
  have hh : clip S f = clip S g := by
    funext x
    by_cases h : x ∈ S
    · simp [clip_apply,h,he x h]
    simp [clip_apply,h]
  rwa [Fits,← hh]

lemma Fits.smul (hf : Fits V S f) (a : ℝ) : Fits V S (a • f) := by
  rw [Fits,map_smul]
  exact (rows V S).smul_mem a hf

lemma Fits.add (hf : Fits V S f) (hg : Fits V S g) : Fits V S (f+g) := by
  rw [Fits,map_add]
  exact (rows V S).add_mem hf hg

lemma Fits.mono (hf : Fits V S f) (h : V ≤ W) : Fits W S f :=
  Submodule.map_mono h hf

variable [Fintype X]

lemma dim_le (V : Space X) (S : Finset X) : dim V S ≤ finrank ℝ V :=
  Submodule.finrank_map_le _ _

lemma dim_mono (V : Space X) (ha : A ⊆ S) : dim V A ≤ dim V S := by
  unfold dim
  rw [← rows_rows V ha]
  exact dim_le _ _

def kernel (V : Space X) (S R : Finset X) : Space X :=
  rows V S ⊓ LinearMap.ker (clip R)

theorem dim_kernel (V : Space X) (hr : R ⊆ S) :
    dim V R + finrank ℝ (kernel V S R) ≤ dim V S := by
  let U := rows V S
  have he := ((clip R).domRestrict U).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at he
  have hm := Submodule.finrank_map_le U.subtype (Submodule.comap U.subtype (LinearMap.ker (clip R)))
  rw [Submodule.map_comap_eq,Submodule.range_subtype] at hm
  unfold dim
  rw [← rows_rows V hr]
  exact (Nat.add_le_add_left hm _).trans he.le

/-- Use a finite supremum to count the dimensions of the kernels just once. -/
def cut (V : Space X) (A : Finset X) (L : Fin k → Finset X) : Space X :=
  univ.sup fun i => kernel V A (A ∩ L i)

omit [Fintype X] in
lemma mem_cut {L : Fin k → Finset X} (i : Fin k) (hf : Fits V A f)
    (hz : ∀ x ∈ A ∩ L i, f x = 0) : clip A f ∈ cut V A L := by
  apply le_sup (f := fun i => kernel V A (A ∩ L i)) (mem_univ i)
  refine ⟨hf,LinearMap.mem_ker.mpr ?_⟩
  rw [clip_clip inter_subset_left]
  funext x
  by_cases h : x ∈ A ∩ L i
  · rw [clip_apply,ite_eq_left h,hz x h]
    rfl
  rw [clip_apply,ite_eq_right h]
  rfl

lemma dim_sup (W : I → Space X) (s : Finset I) :
    finrank ℝ ↥(s.sup W : Space X) ≤ ∑ i ∈ s, finrank ℝ (W i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert,sum_insert hi]
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (W i) (s.sup W)
    omega

/-- The low threshold always refers to the space at the beginning
of the current round, before any of the public deletions. -/
def Low (V : Space X) (S : Finset X) (m : ℕ) (R : Finset X) :=
  m * dim V R + dim V S ≤ m * dim V S

theorem cut_small (ha : A ⊆ S) (L : Fin k → Finset X) (hk : 0 < k)
    (hh : ∀ i, ¬ Low V S (k*q) (A ∩ L i)) :
    q * finrank ℝ (cut V A L) ≤ dim V S := by
  let W (i : Fin k) := kernel V A (A ∩ L i)
  have hp (i : Fin k) : (k*q) * finrank ℝ (W i) ≤ dim V S := by
    have hd := (dim_kernel V (S := A) (R := A ∩ L i) inter_subset_left).trans (dim_mono V ha)
    have hl := Nat.mul_le_mul_left (k*q) hd
    rw [mul_add] at hl
    have he := hh i
    unfold Low at he
    unfold W
    omega
  apply Nat.le_of_mul_le_mul_left _ hk
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ (dim_sup W univ)) ?_
  rw [mul_sum]
  exact (sum_le_sum (fun i _ => hp i)).trans (by simp)

def column (F : X → Y → ℝ) (y : Y) (x : X) := F x y

abbrev block (F : X → Y → ℝ) (S : Finset X) (T : Finset Y) :=
  Matrix.of fun (x : S) (y : T) => F x y

theorem rank_le (hF : ∀ y ∈ T, Fits V S (column F y)) :
    (block F S T).rank ≤ dim V S := by
  let p : (X → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.funLeft ℝ ℝ (Subtype.val : S → X)
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le p (rows V S))
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  refine ⟨_,hF _ y.property,?_⟩
  funext x
  change clip S (column F y.val) x.val = _
  rw [clip_apply,ite_eq_left x.property]
  rfl

end LogRank.IteratedTrace
