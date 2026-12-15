module
public import LogRank.PPTFlags.Power

/-! Coordinates complementary to one retained site, with their own flags. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Sites
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {X A I J : Type} {B S R : X → Type}

abbrev Marks (S : X → Type) (j : X) (s : S j) := Other (fun _ => Bool) S j s

def unzipOther (B : X → Type) (j : X) (s : S j) :
    Other (Flagged B) S j s ≃ Other B S j s × Marks S j s where
  toFun x :=
    ((fun t => (x.1 t).1,fun k t => (x.2 k t).1),(fun t => (x.1 t).2,fun k t => (x.2 k t).2))
  invFun p := (fun t => (p.1.1 t,p.2.1 t),fun k t => (p.1.2 k t,p.2.2 k t))
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq X] [∀ j, DecidableEq (S j)]

def markSite (j : X) (s : S j) : Mask S ≃ Bool × Marks S j s :=
  isolate (fun _ => Bool) j s

def putOne (b : Bool) (x y : A × I) : A × Flags.Site I := (x.1,if b then y.2 else x.2,b)

lemma put_at (j : X) (s : S j) (x : System A B S) (z : Mask S) :
    (atSite A (Flagged B) j s).symm (put z x) =
      ((((atSite A B j s).symm x).1.1,((atSite A B j s).symm x).1.2,z j s),
        (unzipOther B j s).symm (((atSite A B j s).symm x).2,(markSite j s z).2)) := rfl

lemma mix_site (j : X) (s : S j) (x y : System A B S) (z : Mask S)
    (he : ((atSite A B j s).symm x).2 = ((atSite A B j s).symm y).2) :
    ((atSite A B j s).symm (mix z x y)).2 = ((atSite A B j s).symm x).2 := by
  refine Prod.ext ?_ ?_
  · funext t
    change (if z j t.val then y.2 j t.val else x.2 j t.val) = _
    split
    · exact (congrFun (congrArg Prod.fst he) t).symm
    · rfl
  · funext k t
    change (if z k.val t then y.2 k.val t else x.2 k.val t) = _
    split
    · exact (congrFun (congrFun (congrArg Prod.snd he) k) t).symm
    · rfl

lemma put_mix (j : X) (s : S j) (x y : A × B j) (c : Other B S j s)
    (b : Bool) (k : Marks S j s) :
    put ((markSite j s).symm (b,k))
      (mix ((markSite j s).symm (b,k)) (atSite A B j s (x,c)) (atSite A B j s (y,c))) =
    atSite A (Flagged B) j s (putOne b x y,(unzipOther B j s).symm (c,k)) := by
  let z := (markSite j s).symm (b,k)
  have hz : z j s = b := congrArg Prod.fst ((markSite j s).apply_symm_apply (b,k))
  have h (x : A × B j) : (atSite A B j s (x,c)).2 j s = x.2 :=
    congrArg (fun p => p.1.2) ((atSite A B j s).symm_apply_apply (x,c))
  apply (atSite A (Flagged B) j s).symm.injective
  rw [put_at,mix_site j s (atSite A B j s (x,c)) (atSite A B j s (y,c)) z (by simp),
    Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  change ((_,(if z j s then (atSite A B j s (y,c)).2 j s else
    (atSite A B j s (x,c)).2 j s),z j s),_) = _
  rw [hz,h,h]
  rfl




variable [Fintype X] [∀ j, Fintype (B j)] [∀ j, Fintype (S j)]

lemma remove_one (M : Mat (System A (Flagged B) S)) (j : X) (s : S j) :
    reduce (atSite A B j s) (remove M) =
      Flags.removeJoint (reduce (atSite A (Flagged B) j s) M) := by
  ext x y
  let f := atSite A B j s
  let g := atSite A (Flagged B) j s
  let a (c : Other B S j s) (z : Mask S) :=
    M (put z (mix z (f (x,c)) (f (y,c)))) (put z (mix z (f (y,c)) (f (x,c))))
  have h (c : Other B S j s) :
      (∑ z, a c z) = ∑ b : Bool, ∑ k : Marks S j s,
        M (g (putOne b x y,(unzipOther B j s).symm (c,k)))
          (g (putOne b y x,(unzipOther B j s).symm (c,k))) := by
    rw [← (markSite j s).symm.sum_comp (a c),Fintype.sum_prod_type]
    simp only [a,f,g,put_mix]
  rw [reduce_apply,Flags.removeJoint_apply]
  have h' (x y : A × Flags.Site (B j)) :
      reduce g M x y = ∑ c, ∑ k, M (g (x,(unzipOther B j s).symm (c,k)))
          (g (y,(unzipOther B j s).symm (c,k))) := by
    rw [reduce_apply,← (unzipOther B j s).symm.sum_comp
      (fun z => M (g (x,z)) (g (y,z))),Fintype.sum_prod_type]
  simp only [remove_apply]
  change (∑ c, ∑ z, a c z) = reduce g M _ _ + reduce g M _ _
  simp only [h,Fintype.sum_bool,sum_add_distrib,h']
  exact add_comm _ _

lemma remove_right [Fintype A] (M : Mat (System A (Flagged B) S)) (j : X) (s : S j) :
    reduce (Equiv.prodComm (B j) A) (reduce (atSite A B j s) (remove M)) =
      Flags.remove (reduce (Equiv.prodComm _ _) (reduce (atSite A (Flagged B) j s) M)) := by
  rw [remove_one,Flags.remove_right]

end LogRank.PPT.Sites
