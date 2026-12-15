module
public import LogRank.TangentArity.Output

/-! A singleton contraction is a test on exactly one register. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {A I W Y : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype W] [Fintype Y] [DecidableEq Y] (j : Option A)
  (w : Words I {j} → ℝ)

def readSlot (j : Option A) (w : Words I {j} → ℝ) (i : I) := w (fun _ => i)

def slotTest (j : Option A) (w : Words I {j} → ℝ) :=
  let M := push (splitAtSet I {j})
  Mᵀ * (projector w ⊗ₖ (1:Mat (Words I ({j}ᶜ : Finset (Option A))))) * M

omit [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I] in
lemma read_eq (x : Option A → I) :
    w (fun i => x i.val) = readSlot j w (x j) := by
  unfold readSlot
  congr 1
  ext i
  rw [mem_singleton.mp i.property]

omit [Fintype A] [DecidableEq I] in
lemma read_sq :
    readSlot j w ⬝ᵥ readSlot j w = w ⬝ᵥ w := by
  let e : I ≃ Words I {j} :=
    ⟨fun i _ => i,fun z => z ⟨j,mem_singleton_self _⟩,fun _ => rfl,fun z =>
      funext fun i => congrArg z (Subtype.ext (mem_singleton.mp i.property).symm)⟩
  exact e.sum_comp fun z => w z * w z

lemma slot_entry (x y : I × (A → I)) :
    slotTest j w x y =
      readSlot j w (pack I A x j) * readSlot j w (pack I A y j) *
        (if ∀ k, k ≠ j → pack I A x k = pack I A y k then 1 else 0) := by
  have he : (splitAtSet I {j} x).2 = (splitAtSet I {j} y).2 ↔
      ∀ k, k ≠ j → pack I A x k = pack I A y k := by
    refine ⟨fun h k hk => congrFun h ⟨k,by simpa using hk⟩,fun h => ?_⟩
    exact funext fun k => h k.val (fun e => mem_compl.mp k.property (mem_singleton.mpr e))
  rw [slotTest]
  rw [mul_push_apply,push_perm,push_mul_apply,Equiv.symm_symm,kron_entry,
    Matrix.one_apply,if_congr he rfl rfl,projector,vecMulVec_apply]
  exact congrArg (· * _) (congrArg₂ (· * ·) (read_eq j w (pack I A x)) (read_eq j w (pack I A y)))

lemma slot_left (w : Words I ({none} : Finset (Option A)) → ℝ) :
    slotTest none w = projector (readSlot none w) ⊗ₖ (1:Mat (A → I)) := by
  ext x y
  have he : (∀ k, k ≠ (none:Option A) → pack I A x k = pack I A y k) ↔ x.2 = y.2 := by
    refine ⟨fun h => funext fun k => h (some k) (by simp),fun h k hk => ?_⟩
    cases k with
    | none => simp at hk
    | some i => exact congrFun h i
  rw [slot_entry,kron_entry,Matrix.one_apply,if_congr he rfl rfl]
  rfl

lemma slot_right (a : A) (w : Words I {some a} → ℝ) :
    ∃ F : Mat (A → I), slotTest (some a) w = (1:Mat I) ⊗ₖ F := by
  let v := readSlot (some a) w
  refine ⟨Matrix.of fun x y =>
    v (x a) * v (y a) * (if ∀ k, k ≠ a → x k = y k then 1 else 0),?_⟩
  ext x y
  have he : (∀ k, k ≠ some a → pack I A x k = pack I A y k) ↔
      x.1 = y.1 ∧ ∀ k, k ≠ a → x.2 k = y.2 k := by
    refine ⟨fun h => ⟨h none (by simp),fun k hk => h (some k) (by simpa using hk)⟩,
      fun h k hk => ?_⟩
    cases k with
    | none => exact h.1
    | some i => exact h.2 i (by simpa using hk)
  rw [slot_entry,kron_entry,Matrix.one_apply,if_congr he rfl rfl]
  by_cases h : x.1 = y.1
  · simp only [h,true_and,ite_true,one_mul]
    rfl
  simp [h]

end LogRank.TangentArity.Cut
