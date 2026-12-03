```lean
open scoped Pointwise

#check ZMod.cauchy_davenport
#check ZMod.min_le_card_add
#check Finset.card_add_card_le_card_univ
#check Finset.card_union_of_disjoint
#check Finset.card_sdiff_of_subset
#check Finset.card_neg
#check Finset.mem_neg
#check Finset.mem_add
#check Finset.sum_equiv
#check Equiv.sum_comp
#check Equiv.subLeft
#check Equiv.subRight
#check Fintype.sum_prod_type
#check Fintype.sum_bool
#check Finset.sum_ite_mem
#check Finset.card_insert_le
#check Finset.card_le_univ
#check ZMod.card

namespace OrbitGap

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [NeZero p]
abbrev Off (I : Type) (p : ℕ) := I → I → Finset (ZMod p)

def rel (A : Off I p) (a b : I × ZMod p) : Prop :=
  b.2 - a.2 ∈ A a.1 b.1

def ball (A : Off I p) (i j : I) : Finset (ZMod p) :=
  A i j ∪ Finset.univ.biUnion (fun k => A i k + A k j)

def q (A : Off I p) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (ball A i j).card

theorem mem_ball {A : Off I p} {i j : I} {d : ZMod p} :
    d ∈ ball A i j ↔ d ∈ A i j ∨ ∃ k, d ∈ A i k + A k j := by
  simp [ball]

theorem mem_second {A : Off I p} (h : IsOriented (rel A)) (a b : I × ZMod p) :
    b ∈ secondNeighbors (rel A) a ↔
      b.2 - a.2 ∈ ball A a.1 b.1 \ A a.1 b.1 := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, mem_ball]
  constructor
  · rintro ⟨_, hn, c, hac, hcb⟩
    refine ⟨Or.inr ⟨c.1, Finset.mem_add.mpr ⟨_, hac, _, hcb, ?_⟩⟩, hn⟩
    abel
  · rintro ⟨hd, hn⟩
    obtain ⟨k, hk⟩ := hd.resolve_left hn
    obtain ⟨s, hs, t, ht, he⟩ := Finset.mem_add.mp hk
    let c : I × ZMod p := (k, a.2 + s)
    have hac : rel A a c := by simpa [rel, c] using hs
    have hcb : rel A c b := by
      change b.2 - (a.2 + s) ∈ A k b.1
      rwa [show b.2 - (a.2 + s) = t by linear_combination -he]
    exact ⟨fun e => h.asymmetric hac (e ▸ hcb), hn, c, hac, hcb⟩

example {p : ℕ} [Fact p.Prime] (s t : Finset (ZMod p))
    (hs : s.Nonempty) (ht : t.Nonempty) :
    min p (s.card + t.card - 1) ≤ (s + t).card := by
  exact?

end OrbitGap
```
