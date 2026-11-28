import Overfull.CriticalTwoEdgeCertificate
import Overfull.CaoChenLabels

/-! Realization of the three possible intersections of two pairs of spare colors. -/

namespace Overfull.CaoChen.TwoEdgeCertificate
open SimpleGraph LeanPool.Vizing Board

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {D : ℕ}
    (c : PEC G (Fin D)) {x y z w v : V} {a b : Fin D}

omit [DecidableEq V] in
private theorem label_nodes (size : 7≤Fintype.card V) (nd : [x,y,z,w,v].Nodup) :
    ∃ f : Port ↪ V, f 0=x ∧ f 1=y ∧ f 2=z ∧ f 3=w ∧ f 4=v := by
  obtain ⟨f,fix⟩ := extend_list (n:=7) [x,y,z,w,v] nd (by change 5≤7; decide) size
  exact ⟨f,fix 0,fix 1,fix 2,fix 3,fix 4⟩

theorem separate_impossible (nv : 7≤Fintype.card V) (nd : 13≤D)
    (nodes : [x,y,z,w,v].Nodup) (nc : ¬G.lineGraph.Colorable D) (hole : Hole c x y)
    (xz : c.col x z=some a) (yw : c.col y w=some b) (zv : c.col z v=some b)
    {p q r s : Fin D} (colors : [a,b,p,q,r,s].Nodup)
    (h10 : c.IsFree y a)
    (h02 : c.IsFree x p)
    (h32 : c.IsFree w p)
    (h03 : c.IsFree x q)
    (h33 : c.IsFree w q)
    (h04 : c.IsFree x r)
    (h44 : c.IsFree v r)
    (h05 : c.IsFree x s)
    (h45 : c.IsFree v s)
    : False := by
  classical
  obtain ⟨node,n0,n1,n2,n3,n4⟩ := label_nodes nv nodes
  obtain ⟨ink,fix⟩ := extend_list (n:=13) [a,b,p,q,r,s] colors (by change 6≤13; decide) (by simpa using nd)
  have k0 : ink 0=a := fix 0
  have k1 : ink 1=b := fix 1
  have k2 : ink 2=p := fix 2
  have k3 : ink 3=q := fix 3
  have k4 : ink 4=r := fix 4
  have k5 : ink 5=s := fix 5
  apply separate_win V ⟨node,ink⟩ nc c
  constructor
  · change Hole c (node 0) (node 1)
    rwa [n0,n1]
  · intro edge he
    change edge ∈ [⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · change c.col (node 0) (node 2)=some (ink 0)
      rwa [n0,n2,k0]
    · change c.col (node 1) (node 3)=some (ink 1)
      rwa [n1,n3,k1]
    · change c.col (node 2) (node 4)=some (ink 1)
      rwa [n2,n4,k1]
  · intro mark hm
    change mark ∈ [(1,0),(0,2),(3,2),(0,3),(3,3),(0,4),(4,4),(0,5),(4,5)] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change c.IsFree (node 1) (ink 0)
      rwa [n1,k0]
    · change c.IsFree (node 0) (ink 2)
      rwa [n0,k2]
    · change c.IsFree (node 3) (ink 2)
      rwa [n3,k2]
    · change c.IsFree (node 0) (ink 3)
      rwa [n0,k3]
    · change c.IsFree (node 3) (ink 3)
      rwa [n3,k3]
    · change c.IsFree (node 0) (ink 4)
      rwa [n0,k4]
    · change c.IsFree (node 4) (ink 4)
      rwa [n4,k4]
    · change c.IsFree (node 0) (ink 5)
      rwa [n0,k5]
    · change c.IsFree (node 4) (ink 5)
      rwa [n4,k5]

theorem oneShared_impossible (nv : 7≤Fintype.card V) (nd : 13≤D)
    (nodes : [x,y,z,w,v].Nodup) (nc : ¬G.lineGraph.Colorable D) (hole : Hole c x y)
    (xz : c.col x z=some a) (yw : c.col y w=some b) (zv : c.col z v=some b)
    {p q r : Fin D} (colors : [a,b,p,q,r].Nodup)
    (h10 : c.IsFree y a)
    (h02 : c.IsFree x p)
    (h32 : c.IsFree w p)
    (h42 : c.IsFree v p)
    (h03 : c.IsFree x q)
    (h33 : c.IsFree w q)
    (h04 : c.IsFree x r)
    (h44 : c.IsFree v r)
    : False := by
  classical
  obtain ⟨node,n0,n1,n2,n3,n4⟩ := label_nodes nv nodes
  obtain ⟨ink,fix⟩ := extend_list (n:=13) [a,b,p,q,r] colors (by change 5≤13; decide) (by simpa using nd)
  have k0 : ink 0=a := fix 0
  have k1 : ink 1=b := fix 1
  have k2 : ink 2=p := fix 2
  have k3 : ink 3=q := fix 3
  have k4 : ink 4=r := fix 4
  apply oneShared_win V ⟨node,ink⟩ nc c
  constructor
  · change Hole c (node 0) (node 1)
    rwa [n0,n1]
  · intro edge he
    change edge ∈ [⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · change c.col (node 0) (node 2)=some (ink 0)
      rwa [n0,n2,k0]
    · change c.col (node 1) (node 3)=some (ink 1)
      rwa [n1,n3,k1]
    · change c.col (node 2) (node 4)=some (ink 1)
      rwa [n2,n4,k1]
  · intro mark hm
    change mark ∈ [(1,0),(0,2),(3,2),(4,2),(0,3),(3,3),(0,4),(4,4)] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change c.IsFree (node 1) (ink 0)
      rwa [n1,k0]
    · change c.IsFree (node 0) (ink 2)
      rwa [n0,k2]
    · change c.IsFree (node 3) (ink 2)
      rwa [n3,k2]
    · change c.IsFree (node 4) (ink 2)
      rwa [n4,k2]
    · change c.IsFree (node 0) (ink 3)
      rwa [n0,k3]
    · change c.IsFree (node 3) (ink 3)
      rwa [n3,k3]
    · change c.IsFree (node 0) (ink 4)
      rwa [n0,k4]
    · change c.IsFree (node 4) (ink 4)
      rwa [n4,k4]

theorem twoShared_impossible (nv : 7≤Fintype.card V) (nd : 13≤D)
    (nodes : [x,y,z,w,v].Nodup) (nc : ¬G.lineGraph.Colorable D) (hole : Hole c x y)
    (xz : c.col x z=some a) (yw : c.col y w=some b) (zv : c.col z v=some b)
    {p q : Fin D} (colors : [a,b,p,q].Nodup)
    (h10 : c.IsFree y a)
    (h02 : c.IsFree x p)
    (h32 : c.IsFree w p)
    (h42 : c.IsFree v p)
    (h03 : c.IsFree x q)
    (h33 : c.IsFree w q)
    (h43 : c.IsFree v q)
    : False := by
  classical
  obtain ⟨node,n0,n1,n2,n3,n4⟩ := label_nodes nv nodes
  obtain ⟨ink,fix⟩ := extend_list (n:=13) [a,b,p,q] colors (by change 4≤13; decide) (by simpa using nd)
  have k0 : ink 0=a := fix 0
  have k1 : ink 1=b := fix 1
  have k2 : ink 2=p := fix 2
  have k3 : ink 3=q := fix 3
  apply twoShared_win V ⟨node,ink⟩ nc c
  constructor
  · change Hole c (node 0) (node 1)
    rwa [n0,n1]
  · intro edge he
    change edge ∈ [⟨0,2,0⟩,⟨1,3,1⟩,⟨2,4,1⟩] at he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · change c.col (node 0) (node 2)=some (ink 0)
      rwa [n0,n2,k0]
    · change c.col (node 1) (node 3)=some (ink 1)
      rwa [n1,n3,k1]
    · change c.col (node 2) (node 4)=some (ink 1)
      rwa [n2,n4,k1]
  · intro mark hm
    change mark ∈ [(1,0),(0,2),(3,2),(4,2),(0,3),(3,3),(4,3)] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change c.IsFree (node 1) (ink 0)
      rwa [n1,k0]
    · change c.IsFree (node 0) (ink 2)
      rwa [n0,k2]
    · change c.IsFree (node 3) (ink 2)
      rwa [n3,k2]
    · change c.IsFree (node 4) (ink 2)
      rwa [n4,k2]
    · change c.IsFree (node 0) (ink 3)
      rwa [n0,k3]
    · change c.IsFree (node 3) (ink 3)
      rwa [n3,k3]
    · change c.IsFree (node 4) (ink 3)
      rwa [n4,k3]

end Overfull.CaoChen.TwoEdgeCertificate
