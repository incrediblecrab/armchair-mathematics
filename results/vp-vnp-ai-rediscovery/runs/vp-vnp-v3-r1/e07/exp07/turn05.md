```lean
def fiberParity {V I : Type} (A : Type) [CommRing A] [DecidableEq I]
    (s : Finset V) (c : V → I) (i : I) : A :=
  ∑ v ∈ s, if c v = i then 1 else 0

noncomputable def fiberEvenWeight {V I : Type} (A : Type) [CommRing A]
    [DecidableEq I] (s : Finset V) (c : V → I) : A := by
  classical
  exact if ∀ i, fiberParity A s c i = 0 then 1 else 0

theorem fiberParity_remove_pair {V I A : Type} [CommRing A] [CharP A 2]
    [DecidableEq V] [DecidableEq I] (s : Finset V) (c : V → I)
    {u v : V} (hu : u ∉ s) (hv : v ∈ s) (hcol : c v = c u) (i : I) :
    fiberParity A (insert u s) c i = fiberParity A (s.erase v) c i := by
  let d (w : V) : A := if c w = i then 1 else 0
  have he : (∑ w ∈ s.erase v, d w) + d v = ∑ w ∈ s, d w :=
    Finset.sum_erase_add s d hv
  have hd : d v = d u := by simp only [d, hcol]
  change (∑ w ∈ insert u s, d w) = ∑ w ∈ s.erase v, d w
  rw [Finset.sum_insert hu, ← he, hd, add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem fiberEven_laplace {V I A : Type} [CommRing A] [CharP A 2]
    [DecidableEq V] [DecidableEq I] (s : Finset V) (c : V → I)
    {u : V} (hu : u ∉ s) :
    fiberEvenWeight A (insert u s) c =
      ∑ v ∈ s, if c v = c u then fiberEvenWeight A (s.erase v) c else 0 := by
  classical
  have he {v : V} (hv : v ∈ s) (hc : c v = c u) :
      fiberEvenWeight A (s.erase v) c = fiberEvenWeight A (insert u s) c := by
    unfold fiberEvenWeight
    simp only [fiberParity_remove_pair s c hu hv hc]
  symm
  calc
    _ = ∑ v ∈ s, if c v = c u then fiberEvenWeight A (insert u s) c else 0 := by
      apply Finset.sum_congr rfl
      intro v hv
      by_cases hc : c v = c u
      · simp only [hc, if_true, he hv hc]
      · simp only [hc, if_false]
    _ = _ := by
      by_cases hall : ∀ i, fiberParity A (insert u s) c i = 0
      · have hk := hall (c u)
        have hadd : 1 + fiberParity A s c (c u) = 0 := by
          simpa only [fiberParity, Finset.sum_insert hu, if_true] using hk
        have hcnt : fiberParity A s c (c u) = 1 := by
          calc
            _ = (1 + 1) + fiberParity A s c (c u) := by
              rw [CharTwo.add_self_eq_zero, zero_add]
            _ = 1 := by rw [add_assoc, hadd, add_zero]
        simpa only [fiberEvenWeight, if_pos hall, fiberParity] using hcnt
      · simp [fiberEvenWeight, hall]

theorem fiberEven_empty {V I A : Type} [CommRing A]
    [DecidableEq I] (c : V → I) : fiberEvenWeight A ∅ c = 1 := by
  classical
  simp [fiberEvenWeight, fiberParity]
```
