module
public import LogRank.ClassicalDegree.SquareDilation
public import LogRank.SimpleDegree.DilationCentral
public import LogRank.ClassicalDegreeSpec

/-!
# Separating witnesses from a reversible torus

The root and the torus suffice for the whole group. If a Weyl element
reverses the torus, the derived group retains the square scalings.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree
open Subgroup SimpleDegree
open scoped Classical

variable {F G S : Type} [Field F] [Finite F] [Group G] [Finite G] [Group S] [Nontrivial S]

theorem torus_separated {m : ℕ} (u : F → G) (ha : ∀ x y, u (x+y) = u x * u y)
    (hi : Function.Injective u) (D : Fˣ → G)
    (hd : ∀ i x, u x * D i = D i * u ((i:F) * x)) (W : G)
    (hw : ∀ i, D i * W * D i = W) (hc : Nat.card G ≤ Nat.card F^m) (hm : m ≤ 250000)
    (h : CentralImage G S ∨ CentralImage (_root_.commutator G) S) : ManySeparated S := by
  rcases h with ⟨p,hp,hk⟩|⟨p,hp,hk⟩
  · exact dilation_central_separation u ha hi (fun i : Fˣ => (i:F)) Units.val_injective D hd
      p hp hk (by rw [Nat.card_units]; omega) hc hm
  have hs := (Nat.card_le_card_of_injective _ (_root_.commutator G).subtype_injective).trans hc
  by_cases hi' : ∃ i : Fˣ, (i:F) ≠ 1
  · obtain ⟨i,hi'⟩ := hi'
    obtain ⟨I,_,a,hai,hf⟩ := unit_squares (F := F)
    have hq : 0 < Nat.card F - 1 := by rw [← Nat.card_units]; exact Nat.card_pos
    have hI : Nonempty I := Nat.card_pos_iff.mp (by omega : 0 < Nat.card I) |>.1
    exact dilation_central_separation
      (fun x => (⟨u x,root_derived u ha (D i) hi' (hd i) x⟩ : _root_.commutator G))
      (fun x y => Subtype.ext (ha x y)) (fun _ _ h => hi (congrArg Subtype.val h))
      (fun j => (a j : F)^2) hai (fun j => ⟨D (a j) * D (a j),reversed_torus _ _ (hw (a j))⟩)
      (fun j x => Subtype.ext (dilation_sq u D hd (a j) x)) p hp hk hf hs hm
  push Not at hi'
  have hsub : Subsingleton Fˣ := ⟨fun x y => Units.ext ((hi' x).trans (hi' y).symm)⟩
  have hf : Nat.card Fˣ = 1 := by simp
  rw [Nat.card_units] at hf
  let _ := Finite.of_surjective _ hp
  obtain ⟨z,hz⟩ := exists_ne (1:S)
  exact Separation.indexed (zpowers z) z (mem_zpowers z) hz (fun _ : Unit => 1)
    (fun i j hij => False.elim (hij (Subsingleton.elim i j)))
    (separation_size hm Nat.card_pos (by simp [hf]) Nat.card_pos
      ((Nat.card_le_card_of_surjective _ hp).trans hs))

end LogRank.ClassicalDegree
