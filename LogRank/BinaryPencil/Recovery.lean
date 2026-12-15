module
public import LogRank.BinaryPencil.Messages
public import LogRank.BinaryPencil.Matrix
public import LogRank.Ordered.Basic

/-! Communicate a quotient coordinate and a restricted covector, then both remaining output shares. -/
@[expose] public section
noncomputable section
namespace LogRank.BinaryPencil
open Finset
open scoped Classical Pointwise

variable {I U V X Y : Type} [Fintype I] [Fintype U] [Fintype V]


open Module Matrix

def row (x : U → F) : Dual F (U → F) where
  toFun y := x ⬝ᵥ y
  map_add' := dotProduct_add x
  map_smul' a y := dotProduct_smul a x y

theorem split_shares (A : I → Matrix U V F)
    (u : X → U → F) (v : Y → V → F) (p : X → I → F) (q : Y → I → F)
    {s : ℕ} (hs : ∀ z, (pencil A z).rank ≤ s) :
    Split (fun x y i => forms A (u x) (v y) i + p x i + q y i) (2*s) := by
  obtain ⟨W,Z,h,hc⟩ := matrix_compression A s hs
  let L := (V → F) ⧸ W
  let rep := Function.surjInv W.mkQ_surjective
  let a (x : X) := (row (u x)).domRestrict Z
  let b (y : Y) := W.mkQ (v y)
  have hd (y : Y) : v y - rep (b y) ∈ W :=
    (Submodule.Quotient.eq W).mp (Function.surjInv_eq W.mkQ_surjective (b y)).symm
  let d (y : Y) (i : I) : Z := ⟨_,h i _ (hd y)⟩
  let left (z : L) (x : X) (i : I) := forms A (u x) (rep z) i + p x i
  let right (t : Dual F Z) (y : Y) (i : I) := t (d y i) + q y i
  have he (x : X) (y : Y) (i : I) :
      left (b y) x i + right (a x) y i = forms A (u x) (v y) i + p x i + q y i := by
    change (u x ⬝ᵥ (A i *ᵥ rep (b y)) + p x i) +
      (u x ⬝ᵥ (A i *ᵥ (v y - rep (b y))) + q y i) =
        u x ⬝ᵥ (A i *ᵥ v y) + p x i + q y i
    rw [mulVec_sub,dotProduct_sub]
    abel
  exact ⟨L × Dual F Z,fun x y => (b y,a x),fun t => left t.1,fun t => right t.2,
    grow (combine (from_bob (wordSpace L).toEmbedding b)
      (from_alice (wordDual Z) a) Prod.mk) hc,he⟩

theorem share_recovery : ShareRecovery := by
  intro I U V _ _ _ A s hs
  simpa only [id_eq,add_zero] using split_shares A id id (fun _ _ => 0) (fun _ _ => 0) hs

theorem Split.both {g : X → Y → I → F} {n : ℕ} (h : Split g n) :
    ValueProtocol g (n+2*Fintype.card I) := by
  obtain ⟨T,t,a,b,ht,he⟩ := h
  have h := follow ht (fun z x y i => a z x i + b z y i) (fun z => share (a z) (b z))
  simpa only [he] using h

theorem shares (A : I → Matrix U V F)
    (u : X → U → F) (v : Y → V → F) (p : X → I → F) (q : Y → I → F)
    {s : ℕ} (hs : ∀ z, (pencil A z).rank ≤ s) :
    ValueProtocol (fun x y i => forms A (u x) (v y) i + p x i + q y i)
      (2*s + 2*Fintype.card I) := (split_shares A u v p q hs).both

theorem list_recovery : ListRecovery := fun A s hs => (share_recovery A s hs).both

lemma local_output {T : Type} {g : X → Y → T} {n : ℕ} (h : ValueProtocol g n) :
    BobProtocol g n := by
  induction h with
  | leaf z n => exact .leaf (fun _ => z) n
  | alice q H n _ ih => exact .alice q H n ih
  | bob q H n _ ih => exact .bob q H n ih

theorem Split.bob {g : X → Y → I → F} {n : ℕ} (h : Split g n) :
    BobProtocol g (n+Fintype.card I) := by
  obtain ⟨T,t,a,b,ht,he⟩ := h
  have h : ValueProtocol (fun x y => (t x y,a (t x y) x)) (n+Fintype.card I) :=
    follow ht (fun z x _ => (z,a z x)) (fun z =>
      decode (from_alice word.toEmbedding (a z)) (Prod.mk z))
  simpa only [he] using (local_output h).map (fun e y i => e.2 i + b e.1 y i)

theorem bob_recovery : BobRecovery := fun A s hs => (share_recovery A s hs).bob

def bitEmbedding : F ↪ (Fin 1 → Bool) where
  toFun a _ := bit a
  inj' _ _ h := bit.injective (congrFun h 0)

theorem single (A : Matrix U V F) (u : X → U → F) (v : Y → V → F)
    (p : X → F) (q : Y → F) {s : ℕ} (hs : A.rank ≤ s) :
    ValueProtocol (fun x y => u x ⬝ᵥ (A *ᵥ v y) + p x + q y) (s+2) := by
  let W := (toLin' A).range
  let a (z : W) (x : X) := u x ⬝ᵥ z.val + p x
  let b (y : Y) : W := ⟨_,v y,rfl⟩
  have h (z : W) : ValueProtocol (fun x y => a z x + q y) 2 :=
    combine (from_alice bitEmbedding (a z)) (from_bob bitEmbedding q) (· + ·)
  have ht := (transmit (wordSpace W).toEmbedding b (fun z y x => a z x + q y)
    (fun z => (h z).flip)).flip
  apply grow ht
  have he : finrank F W ≤ s := (rank_lin A).symm.le.trans hs
  omega

end LogRank.BinaryPencil
