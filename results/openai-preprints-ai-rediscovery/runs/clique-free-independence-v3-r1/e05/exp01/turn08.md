```lean
namespace IncLift

variable {I C V : Type}

def Off (i : I) (u v : I → C) : Prop := ∀ j, j ≠ i → u j = v j

def Tile (E : I → Set V) (i : I) (u : I → C) : Set ((I → C) × V) :=
  {p | p.2 ∈ E i ∧ Off i u p.1}

def Share (E : I → Set V) (p q : (I → C) × V) : Prop :=
  ∃ i u, p ∈ Tile E i u ∧ q ∈ Tile E i u

theorem off_symm {i : I} {u v : I → C} (h : Off i u v) : Off i v u :=
  fun j hj => (h j hj).symm

theorem off_trans {i : I} {u v w : I → C} (h : Off i u v) (k : Off i v w) :
    Off i u w := fun j hj => (h j hj).trans (k j hj)

theorem tile_off {E : I → Set V} {i : I} {u : I → C} {p q : (I → C) × V}
    (h : p ∈ Tile E i u) (k : q ∈ Tile E i u) : Off i p.1 q.1 :=
  off_trans (off_symm h.2) k.2

theorem mismatch {i : I} {u v : I → C} (ho : Off i u v) (hne : u ≠ v) :
    u i ≠ v i := by
  intro he
  apply hne
  funext j
  by_cases hj : j = i
  · simpa only [hj] using he
  · exact ho j hj

theorem same_tile {E : I → Set V} {i : I} {u v : I → C} {p : (I → C) × V}
    (h : p ∈ Tile E i u) (k : p ∈ Tile E i v) : Tile E i u = Tile E i v := by
  have huv := off_trans h.2 (off_symm k.2)
  ext z
  exact ⟨fun hz => ⟨hz.1, off_trans (off_symm huv) hz.2⟩,
    fun hz => ⟨hz.1, off_trans huv hz.2⟩⟩

theorem tile_linear {E : I → Set V}
    (hE : ∀ i j x y, x ∈ E i → y ∈ E i → x ∈ E j → y ∈ E j → x ≠ y → i = j)
    {i j : I} {u v : I → C} {p q : (I → C) × V} (hne : p ≠ q)
    (hp : p ∈ Tile E i u) (hq : q ∈ Tile E i u)
    (hp' : p ∈ Tile E j v) (hq' : q ∈ Tile E j v) :
    Tile E i u = Tile E j v := by
  have hij : i = j := by
    by_cases hw : p.1 = q.1
    · exact hE i j p.2 q.2 hp.1 hq.1 hp'.1 hq'.1 (fun e => hne (Prod.ext hw e))
    · by_contra ht
      exact mismatch (tile_off hp hq) hw ((tile_off hp' hq') i ht)
  subst j
  exact same_tile hp hp'

theorem capture {E : I → Set V} {i : I} {u : I → C} {p z : (I → C) × V}
    (hp : p ∈ Tile E i u) (hs : Share E p z) (hd : p.1 i ≠ z.1 i) :
    z ∈ Tile E i u := by
  obtain ⟨j,v,hp',hz⟩ := hs
  have he : i = j := by
    by_contra hn
    exact hd ((tile_off hp' hz) i hn)
  subst j
  rw [same_tile hp hp']
  exact hz

theorem transverse_clique_captured {E : I → Set V} {i : I} {u : I → C}
    {p q z : (I → C) × V} (hp : p ∈ Tile E i u) (hq : q ∈ Tile E i u)
    (hne : p.1 ≠ q.1) (hpz : Share E p z) (hqz : Share E q z) :
    z ∈ Tile E i u := by
  by_cases hd : p.1 i = z.1 i
  · exact capture hq hqz (fun e => mismatch (tile_off hp hq) hne (hd.trans e.symm))
  · exact capture hp hpz hd

#check Sym2.eq_iff
#check Sym2.mem_iff
#check SimpleGraph.mem_edgeSet
#check SimpleGraph.IsIndepSet.card_le_indepNum
#check SimpleGraph.exists_isNIndepSet_indepNum
#check SimpleGraph.indepNum_le
#check SimpleGraph.cliqueFree_iff
#check SimpleGraph.card_neighborFinset_eq_degree

end IncLift
```
