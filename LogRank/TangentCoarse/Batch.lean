module
public import LogRank.TangentCoarse.Entropy
public import LogRank.TangentOptimize.Certificate
public import LogRank.ScaleTransfer.Stack

/-!
# Finite variable-space lists for naming and test preparation
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize

structure Batch (α : Type 1) where
  I : Type
  [fin : Fintype I]
  get : I → α

attribute [instance] Batch.fin

namespace Batch
variable {α : Type 1}

abbrev empty (α : Type 1) : Batch α := ⟨Empty,Empty.elim⟩
abbrev push (b : Batch α) (x : α) : Batch α := ⟨Option b.I,fun i => i.elim x b.get⟩
abbrev join (b b' : Batch α) : Batch α := ⟨b.I ⊕ b'.I,Sum.elim b.get b'.get⟩
def count (b : Batch α) : ℝ := Fintype.card b.I
def All (b : Batch α) (P : α → Prop) : Prop := ∀ i, P (b.get i)

lemma count_push (b : Batch α) (x : α) : (b.push x).count = b.count + 1 := by
  simp [push,count]

lemma count_join (b b' : Batch α) : (b.join b').count = b.count + b'.count := by
  simp [join,count]

lemma all_push {b : Batch α} {x : α} {P : α → Prop} :
    (b.push x).All P ↔ P x ∧ b.All P := by
  constructor
  · exact fun h => ⟨h none,fun i => h (some i)⟩
  · rintro ⟨h,h'⟩ (_|i)
    · exact h
    · exact h' i

lemma all_join {b b' : Batch α} {P : α → Prop} :
    (b.join b').All P ↔ b.All P ∧ b'.All P := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩
  · rintro ⟨h,h'⟩ (i|i)
    · exact h i
    · exact h' i

lemma All.imp {b : Batch α} {P Q : α → Prop} (h : b.All P) (g : ∀ x, P x → Q x) :
    b.All Q := fun i => g _ (h i)

end Batch

structure Slot (X : Type) where
  Y : Type
  [fin : Fintype Y]
  v : X → Y → ℝ

structure Probe (X U : Type) where
  Y : Type
  [fin : Fintype Y]
  z : X → U × Y → ℝ

attribute [instance] Slot.fin Probe.fin

variable {X U Y P : Type} [Fintype X] [Fintype U] [Fintype Y] [Fintype P]
    {μ ν : Law X} {N K M b T δ : ℝ}

def Slot.Valid (μ : Law X) (N : ℝ) (e : Slot X) : Prop :=
  Bdd μ e.v 1 ∧ (Fintype.card e.Y:ℝ) ≤ N

def Slot.Read (μ : Law X) (p : X → P → ℝ) (b : ℝ) (e : Slot X) : Prop := Named μ p e.v b

def Probe.Valid (μ : Law X) (K N M : ℝ) (z : Probe X U) : Prop :=
  Certificate μ z.z K M ∧ (Fintype.card z.Y:ℝ) ≤ N

def Probe.Ready (μ : Law X) (T δ : ℝ) (z : Probe X U) : Prop := Almost μ z.z T δ

lemma Slot.Valid.restrict {e : Slot X} (h : e.Valid μ N) (hν : ν.AC μ) : e.Valid ν N :=
  ⟨fun x hx => h.1 x (hν x hx),h.2⟩

lemma Slot.Read.restrict {e : Slot X} {v : X → P → ℝ}
    (h : e.Read μ v b) (hν : ν.AC μ) : e.Read ν v b := by
  obtain ⟨A,hA,he⟩ := h
  exact ⟨A,hA,fun x hx => he x (hν x hx)⟩

lemma Probe.Valid.mono {e : Probe X U} {M' : ℝ}
    (h : e.Valid μ K N M) (hM : M ≤ M') : e.Valid μ K N M' :=
  ⟨h.1.mono hM,h.2⟩

lemma Probe.Ready.restrict {e : Probe X U} (h : e.Ready μ T δ)
    (hν : ν.AC μ) : e.Ready ν T δ := (show Almost μ e.z T δ from h).restrict hν

namespace Batch
variable {F : Batch (Slot X)}

lemma dimension (F : Batch (Slot X)) (h : F.All (Slot.Valid μ N)) :
    (Fintype.card (ScaleTransfer.Packed fun i => (F.get i).Y):ℝ) ≤ 2 + F.count*N := by
  rw [Fintype.card_sum,Fintype.card_bool,Fintype.card_sigma,Nat.cast_add,
    Nat.cast_ofNat,Nat.cast_sum]
  refine add_le_add le_rfl ?_
  simpa [count] using
    (sum_le_sum (s := univ) (fun i _ => (h i).2) :
      ∑ i, (Fintype.card (F.get i).Y:ℝ) ≤ ∑ _ : F.I, N)

lemma named_read (p : Signal μ P) (e : Y ↪ P) (hb : √(packedEnergy F.I) ≤ b)
    {v : X → Y → ℝ} (h : ∀ x, v x = √(packedEnergy F.I) • (p.v x ∘ e)) :
    Named μ p.v v b := by
  refine ⟨_,((Op.of_small (read_small e)).scale (sqrt_nonneg _)).mono
    ((mul_one _).le.trans hb),fun x _ => ?_⟩
  rw [smul_mulVec,read_apply,h]

/-- A single program names the entire batch together with the constant field.
The proof uses the same padded orthogonal sum as simultaneous regularization. -/
theorem program (F : Batch (Slot X)) (h : F.All (Slot.Valid μ N))
    (hb : 4*(2 + F.count) ≤ b) :
    ∃ (P : Type) (_ : Fintype P) (p : Signal μ P),
      0 < Fintype.card P ∧ (Fintype.card P:ℝ) ≤ 2+F.count*N ∧
      Named μ p.v (fun _ (_ : Unit) => 1) b ∧ F.All (Slot.Read μ p.v b) := by
  let A : F.I → Type := fun i => (F.get i).Y
  let f : ∀ i, X → A i → ℝ := fun i => (F.get i).v
  have hL := energy_pos F.I
  let p : Signal μ (ScaleTransfer.Packed A) := {
    v := fun x => (√(packedEnergy F.I))⁻¹ • pack f x
    unit := by
      intro x hx
      rw [dot_scale, inv_pow, sq_sqrt hL.le, pack_size (fun i =>
        ((h i).1 x hx).trans (by norm_num)), inv_mul_cancel₀ hL.ne'] }
  have hs (x : X) : √(packedEnergy F.I) • p.v x = pack f x :=
    smul_inv_smul₀ (sqrt_pos.mpr hL).ne' _
  have hb' : √(packedEnergy F.I) ≤ b := by
    refine le_trans ?_ (show packedEnergy F.I ≤ b from hb)
    apply sqrt_le_iff.mpr
    refine ⟨hL.le,le_self_pow₀ ?_ (by decide)⟩
    unfold packedEnergy
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card F.I)]
  refine ⟨ScaleTransfer.Packed A,inferInstance,p,?_,F.dimension h,?_,?_⟩
  · exact Fintype.card_pos_iff.mpr ⟨Sum.inl true⟩
  · exact named_read p (constSlot A) hb' (fun x => funext fun j =>
      (congrFun (hs x) (constSlot A j)).symm)
  · intro i
    exact named_read p (slot A i) hb' (fun x => funext fun j =>
      (congrFun (hs x) (slot A i j)).symm)

end Batch
end LogRank.TangentCoarse

