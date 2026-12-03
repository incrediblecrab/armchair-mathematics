```lean
open scoped Pointwise

#check ZMod.cauchy_davenport
#check ZMod.cauchyDavenport
#check Finset.cauchy_davenport
#check ZMod.card
#check Finset.mem_add
#check Finset.card_lt_card
#check Finset.card_le_card_of_injOn
#check Finset.card_image_of_injective
#check Finset.card_union_of_disjoint
#check Finset.card_insert_of_notMem

example {p : ℕ} [Fact p.Prime] (s t : Finset (ZMod p))
    (hs : s.Nonempty) (ht : t.Nonempty) :
    min p (s.card + t.card - 1) ≤ (s + t).card := by exact?
```
