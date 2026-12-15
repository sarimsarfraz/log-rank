module
public import LogRank.SongZhang.Rectangles
public import LogRank.SongBridge.Total
public import LogRank.SongOverlap
public import LogRank.SongMixed
public import LogRank.SongLast
public import LogRank.SongRegular

/-! The Song–Zhang bound for deterministic communication from matrix rank. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang
open Real

theorem Gram.rectangles : Gram.Rectangles := Gram.rectangles_of mixed Gram.overlap Gram.last

/-- The bound includes empty domains and matrices of rank zero. -/
theorem cube_root_total :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := (Matrix.of fun x y => g (f x y)).rank
      ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (r:ℝ)^(1/3:ℝ) * log (2*(r:ℝ))^7 :=
  bridge_total regularization Gram.rectangles

/-- The two symbols may be represented by any two distinct real numbers. -/
theorem cube_root_arbitrary :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (g : Bool → ℝ), Function.Injective g → ∀ f : X → Y → Bool,
      let r := (Matrix.of fun x y => g (f x y)).rank
      1 ≤ r → ∃ n : ℕ, Protocol f n ∧ (n:ℝ) ≤ C * (r:ℝ)^(1/3:ℝ) * log (2*(r:ℝ))^7 :=
  bridge_arbitrary regularization Gram.rectangles

theorem cube_root : Powers.CubeRoot := bridge regularization Gram.rectangles

end LogRank.SongZhang
