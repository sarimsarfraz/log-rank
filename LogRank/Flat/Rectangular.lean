module
public import LogRank.Flat.Budget

/-!
# Arbitrary rectangular Hankel and Toeplitz signs

If either side is short then that player can send the entire index
and the other player returns the answer. Otherwise both sides admit
the flat extension. The cost formula includes rank zero.
-/
@[expose] public section
noncomputable section
namespace LogRank.Flat
open Real
open scoped Classical

variable {B : ℕ → ℝ} {r : ℕ}

lemma send_side_budget {X Y : Type} [Fintype X] (ha : AdditionBudget B)
    (hr : 0 < r) (hx : Fintype.card X ≤ width r) (A : X → Y → Bool) :
    ∃ k : ℕ, Protocol A k ∧ (k:ℝ) ≤ boxCost B 0 1 r := by
  let e := Fintype.equivFin X
  have hp := Protocol.select e (fun i _ y => A (e.symm i) y)
    (n := 1) (fun i => Protocol.bob (A (e.symm i)) (fun b _ _ => b) 0
      (fun b => Protocol.leaf b 0))
  simp only [Equiv.symm_apply_apply] at hp
  refine ⟨_,hp,?_⟩
  have hb : 0 < bits 0 1 r := by
    rw [bits,one_mul]
    exact Nat.clog_pos (by decide) (one_lt_pow₀ (by omega) (by decide))
  have hs : Nat.clog 2 (Fintype.card X) ≤ bits 0 1 r := by
    rw [bits,one_mul]
    exact Nat.clog_mono_right _ (hx.trans ((width_le 0 hr).trans
      (Nat.pow_le_pow_right (by omega) (by decide))))
  have ht : (↑(1 + Nat.clog 2 (Fintype.card X)):ℝ) ≤ 2 * (bits 0 1 r:ℝ) := by
    exact_mod_cast (show 1 + Nat.clog 2 (Fintype.card X) ≤ 2 * bits 0 1 r by omega)
  exact ht.trans ((bits_le 0 1 hr).trans (le_add_of_nonneg_right (ha.nonneg _)))

theorem interval_budget (ha : AdditionBudget B) (n m : ℕ) (F : (Unit → ℤ) → Bool) :
    let _ : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
    ∃ k : ℕ, Protocol (fun x : Unit → Fin n => fun y : Unit → Fin m =>
      F (point (n := fun _ => n) x + point (n := fun _ => m) y)) k ∧
      (k:ℝ) ≤ boxCost B 0 1 (matrix (fun _ => n) (fun _ => m) F).rank := by
  intro inst
  let N (_ : Unit) := n
  let M (_ : Unit) := m
  let r := (matrix N M F).rank
  rcases Nat.eq_zero_or_pos r with hr|hr
  · simpa only [Fintype.card_unit] using zero_box_budget (n := N) (m := M) (f := F) ha hr 0
  rcases le_total (width r) n with hn|hn
  · rcases le_total (width r) m with hm|hm
    · have hh : Admissible 0 (matrix N M F).rank N M := fun _ => Or.inl ⟨hn,hm⟩
      simpa only [Fintype.card_unit] using box_budget (n := N) (m := M) (f := F) ha hh
    obtain ⟨k,hp,hk⟩ := send_side_budget ha hr (X := Unit → Fin m)
      (by simpa using hm) (fun y x => F (point (n := N) x + point (n := M) y))
    exact ⟨k,hp.flip,hk⟩
  exact send_side_budget (X := Unit → Fin n) (Y := Unit → Fin m) ha hr (by simpa using hn) _

theorem hankel_budget (ha : AdditionBudget B) (n m : ℕ) (f : ℕ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f (x.val + y.val)) k ∧
      (k:ℝ) ≤ boxCost B 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f (x.val + y.val))).rank := by
  let : DecidableEq Unit := fun a b => Classical.propDecidable (a=b)
  let N (_ : Unit) := n
  let M (_ : Unit) := m
  let F (z : Unit → ℤ) := f (z ()).toNat
  let A := Matrix.of fun (x : Fin n) (y : Fin m) => sign (f (x.val+y.val))
  let e := (Equiv.funUnique Unit (Fin n)).symm
  let d := (Equiv.funUnique Unit (Fin m)).symm
  have he : matrix N M F = Matrix.reindex e d A := by
    ext x y
    change sign (f (((x ()).val:ℤ) + (y ()).val).toNat) = sign (f ((x ()).val+(y ()).val))
    congr 2
  obtain ⟨k,hp,hc⟩ := interval_budget ha n m F
  rw [he,Matrix.rank_reindex] at hc
  refine ⟨k,?_,hc⟩
  have hh (x : Fin n) (y : Fin m) : F (point (n := N) (e x) + point (n := M) (d y)) =
      f (x.val+y.val) := by
    change f ((x.val:ℤ)+y.val).toNat = _
    congr 1
  simpa only [hh] using hp.precomp e d

theorem toeplitz_budget (ha : AdditionBudget B) (n m : ℕ) (f : ℤ → Bool) :
    ∃ k : ℕ, Protocol (fun (x : Fin n) (y : Fin m) => f ((x.val:ℤ) - y.val)) k ∧
      (k:ℝ) ≤ boxCost B 0 1
        (Matrix.of fun (x : Fin n) (y : Fin m) => sign (f ((x.val:ℤ) - y.val))).rank := by
  let F (z : ℕ) := f ((z:ℤ) - (m:ℤ) + 1)
  let A := Matrix.of fun (x : Fin n) (y : Fin m) => sign (f ((x.val:ℤ)-y.val))
  have h (x : Fin n) (y : Fin m) : F (x.val+y.rev.val) = f ((x.val:ℤ)-y.val) := by
    unfold F
    apply congrArg f
    rw [Fin.val_rev]
    omega
  have he : (Matrix.of fun (x : Fin n) (y : Fin m) => sign (F (x.val+y.val))) =
      Matrix.reindex (Equiv.refl _) Fin.revPerm A := by
    ext x y
    change sign (F (x.val+y.val)) = sign (f ((x.val:ℤ)-y.rev.val))
    simpa only [Fin.rev_rev] using congrArg sign (h x y.rev)
  obtain ⟨k,hp,hc⟩ := hankel_budget ha n m F
  rw [he,Matrix.rank_reindex] at hc
  exact ⟨k,by simpa only [h,id] using hp.precomp id Fin.rev,hc⟩

end LogRank.Flat
