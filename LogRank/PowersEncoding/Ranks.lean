module
public import LogRank.PowersRank.Copies
public import LogRank.PowersRank.Basic

/-!
# Simultaneous tensor ranks for arbitrary Boolean encodings

An injective real-valued encoding can be replaced by a ternary
encoding, preserving the zero set. Every ordinary and tensor rank
of every submatrix changes by at most a factor of two.

Fix one column and split the rows by the Boolean value in that column.
The affine transformation on entries becomes linear within each class
by using the fixed column for the constant term. If a class has zero
there, preservation of zero makes the constant term vanish. Tensoring
the two linear maps separately gives an estimate independent of degree.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersRank
open Fractional Finset Matrix Real
open scoped Classical Matrix
variable {X Y : Type} [Fintype X] [Fintype Y] {g h : Bool → ℝ}

lemma affine_bool (hg : Function.Injective g) (h : Bool → ℝ) :
    ∃ a b : ℝ, ∀ c, h c = a * g c + b := by
  let a := (h true - h false) / (g true - g false)
  have he : a * (g true - g false) = h true - h false :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr (hg.ne (by decide)))
  refine ⟨a,h false - a * g false,fun c => ?_⟩
  cases c <;> linarith only [he]

lemma anchor_power (f : X → Y → Bool) (hg : Function.Injective g)
    (hz : ∀ c, g c = 0 → h c = 0) (m : ℕ) (y₀ : Y) (c : Bool) :
    rankOn (rowPower (of fun x y => h (f x y)) m) (univ.filter (fun x => f x y₀ = c)) univ ≤
      (rowPower (of fun x y => g (f x y)) m).rank := by
  obtain ⟨a,b,he⟩ := affine_bool hg h
  let S := univ.filter (fun x => f x y₀ = c)
  let L : Matrix Y Y ℝ := of fun y z =>
    (if z = y then a else 0) + (if z = y₀ then b / g c else 0)
  let M : Matrix X Y ℝ := of fun x y => g (f x y)
  let N : Matrix X Y ℝ := of fun x y => h (f x y)
  let i (x : S) := x.val
  have hf : b / g c * g c = b := by
    by_cases h₀ : g c = 0
    · have hh := he c
      rw [hz c h₀,h₀] at hh
      simp [show b = 0 by linarith only [hh]]
    exact div_mul_cancel₀ _ h₀
  have hp (x : S) : (N.submatrix i id) x = (1:ℝ) • (L *ᵥ (M.submatrix i id) x) := by
    ext y
    have hx : f x.val y₀ = c := (mem_filter.mp x.property).2
    simp [L,M,N,mulVec,dotProduct,add_mul,sum_add_distrib,ite_mul,i,hx,hf,he]
  have h₁ : rankOn (rowPower N m) S univ ≤ (rowPower (N.submatrix i id) m).rank :=
    (rowPower (N.submatrix i id) m).rank_submatrix_le id
      (fun y : ↥(univ : Finset (Fin m → Y)) => y.val)
  refine h₁.trans ?_
  rw [power_map _ _ (fun _ => 1) _ hp]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rowPower_submatrix_le M m i id))

theorem encoded_power (f : X → Y → Bool) (hg : Function.Injective g)
    (hz : ∀ c, g c = 0 → h c = 0) (m : ℕ) :
    (rowPower (of fun x y => h (f x y)) m).rank ≤
      2 * (rowPower (of fun x y => g (f x y)) m).rank := by
  cases isEmpty_or_nonempty Y with
  | inl hY =>
    have he : (of fun x y => h (f x y)) = (of fun x y => g (f x y)) := by
      ext x y
      exact (hY.false y).elim
    rw [he,two_mul]
    exact Nat.le_add_right _ _
  | inr hY =>
    obtain ⟨y₀⟩ := hY
    let R (c : Bool) := univ.filter (fun x => f x y₀ = c)
    have hR : (univ : Finset X) = R true ∪ R false := by
      ext x
      cases hx : f x y₀ <;> simp [R,hx]
    rw [← rankOn_univ,hR,two_mul]
    exact (rankOn_union _ _ _ _).trans
      (Nat.add_le_add (anchor_power f hg hz m y₀ true) (anchor_power f hg hz m y₀ false))

theorem encoded_degree (f : X → Y → Bool) (hg : Function.Injective g)
    (hz : ∀ c, g c = 0 → h c = 0) (m : ℕ) :
    degree (of fun x y => h (f x y)) m ≤ 2 * degree (of fun x y => g (f x y)) m := by
  rw [degree,degree,mul_min_of_nonneg _ _ (Nat.zero_le 2)]
  exact min_le_min (encoded_power f hg hz m) (encoded_power (fun y x => f x y) hg hz m)

theorem encoded_rank (f : X → Y → Bool) (hg : Function.Injective g)
    (hz : ∀ c, g c = 0 → h c = 0) :
    (of fun x y => h (f x y)).rank ≤ 2 * (of fun x y => g (f x y)).rank := by
  have hi : (rowPower (of fun x y => g (f x y)) 1).rank ≤ (of fun x y => g (f x y)).rank := by
    have he : rowPower (of fun x y => g (f x y)) 1 =
        (of fun x y => g (f x y)).submatrix id (fun a : Fin 1 → Y => a 0) := by
      ext x a
      simp [rowPower]
    rw [he]
    exact rank_submatrix_le _ _ _
  exact (rank_le_rowPower _ (m := 1) (by decide)).trans
    ((encoded_power f hg hz 1).trans (Nat.mul_le_mul_left _ hi))

def simple (g : Bool → ℝ) (b : Bool) : ℝ :=
  if g b = 0 then 0 else if b then 1 else -1

theorem simple_values (g : Bool → ℝ) (b : Bool) :
    simple g b = -1 ∨ simple g b = 0 ∨ simple g b = 1 := by
  cases b <;> unfold simple <;> split <;> simp

theorem simple_zero (g : Bool → ℝ) (b : Bool) : simple g b = 0 ↔ g b = 0 := by
  cases b <;> simp [simple]

theorem simple_inj (hg : Function.Injective g) : Function.Injective (simple g) := by
  have hh := hg.ne (show false ≠ true by decide)
  have he : simple g false ≠ simple g true := by
    by_cases hf : g false = 0
    · have ht : g true ≠ 0 := fun ht => hh (hf.trans ht.symm)
      norm_num [simple,hf,ht]
    by_cases ht : g true = 0 <;> norm_num [simple,hf,ht]
  rintro (_|_) (_|_) h <;> simp_all

def canonical (M : X → Y → Bool) (g : Bool → ℝ) : Matrix X Y ℝ :=
  of fun x y => g (M x y)

theorem compare_simple (f : X → Y → Bool) (hg : Function.Injective g) (m : ℕ) :
    let M := canonical f g
    let N := canonical f (simple g)
    N.rank ≤ 2*M.rank ∧ M.rank ≤ 2*N.rank ∧
      degree N m ≤ 2*degree M m ∧ degree M m ≤ 2*degree N m := by
  have hi := simple_inj hg
  have h₁ : ∀ c, g c = 0 → simple g c = 0 := fun c => (simple_zero g c).mpr
  have h₂ : ∀ c, simple g c = 0 → g c = 0 := fun c => (simple_zero g c).mp
  exact ⟨encoded_rank f hg h₁,encoded_rank f hi h₂,encoded_degree f hg h₁ m,
    encoded_degree f hi h₂ m⟩

omit [Fintype X] [Fintype Y] in
theorem compare_blocks (f : X → Y → Bool) (hg : Function.Injective g) (m : ℕ)
    (S : Finset X) (T : Finset Y) :
    let M := canonical f g
    let N := canonical f (simple g)
    rankOn N S T ≤ 2 * rankOn M S T ∧ rankOn M S T ≤ 2 * rankOn N S T ∧
    degree (N.submatrix (fun x : S => x.val) (fun y : T => y.val)) m ≤
      2 * degree (M.submatrix (fun x : S => x.val) (fun y : T => y.val)) m ∧
    degree (M.submatrix (fun x : S => x.val) (fun y : T => y.val)) m ≤
      2 * degree (N.submatrix (fun x : S => x.val) (fun y : T => y.val)) m :=
  compare_simple (fun x : S => fun y : T => f x.val y.val) hg m

end LogRank.PowersRank
