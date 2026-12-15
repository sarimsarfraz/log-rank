module
public import LogRank.Chief.Small
public import Mathlib.Tactic.Group

/-!
# Descending products of quotient representatives

For a processed prefix z, the unprocessed word has the form z*x with
x in N i. A selected level contributes one new letter immediately
after z. At all other levels the adjustment is moved to the left of
z, where it contributes to the common complement instead.
-/

@[expose] public section
noncomputable section
namespace LogRank.Chief
open Subgroup
open scoped Classical commutatorElement

variable {G : Type} [Group G] {B : ℝ}

/-- Product of the first i terms in descending order of their indices. -/
def word (d : ℕ → G) (i : ℕ) := ((List.range i).reverse.map d).prod

@[simp] lemma word_zero (d : ℕ → G) : word d 0 = 1 := rfl

lemma word_succ (d : ℕ → G) (i : ℕ) : word d (i+1) = d i * word d i := by
  simp [word,List.range_succ]

lemma word_add (d : ℕ → G) (i j : ℕ) :
    word d (i+j) = word (fun a => d (i+a)) j * word d i := by
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc,word_succ,ih,word_succ _ j,mul_assoc]

lemma word_split (d : ℕ → G) {i n : ℕ} (h : i ≤ n) :
    word d n = word (fun a => d (i+a)) (n-i) * word d i := by
  simpa only [Nat.add_sub_of_le h] using word_add d i (n-i)

lemma word_congr {d e : ℕ → G} {n : ℕ} (h : ∀ i < n, d i = e i) : word d n = word e n := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [word_succ,word_succ,h i (Nat.lt_succ_self i),ih (fun j hj => h j (by omega))]

lemma word_update (d : ℕ → G) (i : ℕ) (t : G) :
    word (Function.update d i t) (i+1) = t * word d i := by
  rw [word_succ,Function.update_self]
  exact congrArg (t * ·) (word_congr (fun j hj => Function.update_of_ne hj.ne _ _))

namespace Series
variable (S : Series G B)

lemma word_mem {d : ℕ → G} {n : ℕ} (h : ∀ i < n, d i ∈ S.N (i+1)) :
    word d n ∈ S.N n := by
  induction n with
  | zero => exact one_mem _
  | succ i ih =>
    rw [word_succ]
    exact mul_mem (h i (Nat.lt_succ_self _))
      (S.monotone (Nat.le_succ i) (ih fun j hj => h j (by omega)))

variable [Finite G]

/-- A set of admissible representatives at each level. No consistency
assumption on the different choices is required. -/
structure Representatives (D : ℕ → Set G) : Prop where
  big : ∀ i < S.depth, S.large i →
    ∀ q : S.Q i, ∃ t : S.T i, (t:G) ∈ D i ∧ S.φ i t = q
  small : ∀ i < S.depth, ¬ S.large i → (1:G) ∈ D i

variable {D : ℕ → Set G}

lemma cover_step (hD : S.Representatives D) {i : ℕ} (hi : i < S.depth)
    (z x : G) (hx : x ∈ S.N (i+1)) :
    ∃ c : S.C, ∃ t ∈ D i, ∃ y ∈ S.N i, z*x = (c:G)*(z*t)*y := by
  by_cases hl : S.large i
  · obtain ⟨t,ht,he⟩ := hD.big i hi hl (S.p i ⟨x,hx⟩)
    let t' : S.N (i+1) := ⟨t,S.T_le i t.property⟩
    have hy : t'⁻¹*(⟨x,hx⟩ : S.N (i+1)) ∈ (S.p i).ker := by
      change S.p i (t'⁻¹ * _) = 1
      rw [map_mul,map_inv,show S.p i t' = _ from he,inv_mul_cancel]
    exact ⟨1,t,ht,(t:G)⁻¹*x,(S.ker i _).mp hy,by simp [mul_assoc]⟩
  obtain ⟨y,hy,hc⟩ := S.adjust_small hl ((S.normal (i+1)).conj_mem x hx z)
  have hh : z⁻¹*y⁻¹*z ∈ S.N i := by
    simpa only [inv_inv] using (S.normal i).conj_mem y⁻¹ (inv_mem hy) z⁻¹
  refine ⟨⟨_,hc⟩,1,hD.small i hi hl,_,hh,?_⟩
  change z*x = z*x*z⁻¹*y*(z*1)*(z⁻¹*y⁻¹*z)
  group

theorem cover_prefix (hD : S.Representatives D) (i : ℕ) (hi : i ≤ S.depth)
    (z x : G) (hx : x ∈ S.N i) :
    ∃ (c : S.C) (d : ℕ → G), (∀ j < i, d j ∈ D j) ∧
      z*x = (c:G) * z * word d i := by
  induction i generalizing z x with
  | zero =>
    rw [S.bottom,mem_bot] at hx
    exact ⟨1,fun _ => 1,fun j h => (Nat.not_lt_zero j h).elim,by simp [hx]⟩
  | succ i ih =>
    obtain ⟨c,t,ht,y,hy,he⟩ := S.cover_step hD hi z x hx
    obtain ⟨c',d,hd,h⟩ := ih (Nat.le_of_succ_le hi) (z*t) y hy
    refine ⟨c*c',Function.update d i t,fun j hj => ?_,?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
      · rw [Function.update_of_ne hj.ne]
        exact hd _ hj
      rwa [Function.update_self]
    rw [word_update,he,mul_assoc (c:G),h]
    simp [mul_assoc]

theorem chart_cover (hD : S.Representatives D) (g : G) :
    ∃ (c : S.C) (d : ℕ → G), (∀ i < S.depth, d i ∈ D i) ∧
      g = (c:G) * ((List.range S.depth).reverse.map d).prod := by
  simpa only [one_mul,mul_one,word] using
    S.cover_prefix hD S.depth le_rfl 1 g (by rw [S.top]; exact mem_top _)


section Parameters
variable {A : Fin S.depth → Type}

/-- Evaluate the product with one parameter of the appropriate type at
each level. Values outside the finite product are always the identity. -/
def letters (d : ∀ i, A i → G) (a : ∀ i, A i) (n : ℕ) : G :=
  if h : n < S.depth then d ⟨n,h⟩ (a ⟨n,h⟩) else 1

def evaluation (d : ∀ i, A i → G) (x : S.C × (∀ i, A i)) : G :=
  x.1.val * word (S.letters d x.2) S.depth

/-- Surjectivity of the concrete finite product parametrization. -/
theorem evaluation_surjective (d : ∀ i, A i → G)
    (hl : ∀ i : Fin S.depth, S.large i.val → ∀ q : S.Q i.val,
      ∃ t : S.T i.val, (t:G) ∈ Set.range (d i) ∧ S.φ i.val t = q)
    (hs : ∀ i : Fin S.depth, ¬ S.large i.val → (1:G) ∈ Set.range (d i)) :
    Function.Surjective (S.evaluation d) := by
  let D (n : ℕ) := if h : n < S.depth then Set.range (d ⟨n,h⟩) else Set.univ
  have hr : S.Representatives D := by
    constructor
    · intro i hi hb q
      simpa only [D,dite_eq_left hi] using hl ⟨i,hi⟩ hb q
    intro i hi hb
    simpa only [D,dite_eq_left hi] using hs ⟨i,hi⟩ hb
  intro g
  obtain ⟨c,e,he,hg⟩ := S.chart_cover hr g
  have hm (i : Fin S.depth) : ∃ x : A i, d i x = e i.val := by
    have h := he i.val i.isLt
    rw [show D i.val = Set.range (d i) from dite_eq_left i.isLt] at h
    exact h
  choose a ha using hm
  refine ⟨(c,a),?_⟩
  change (c:G) * word (S.letters d a) S.depth = g
  rw [hg]
  refine congrArg ((c:G) * ·) (word_congr ?_)
  intro i hi
  rw [letters,dite_eq_left hi,ha]

end Parameters
end Series
end LogRank.Chief
