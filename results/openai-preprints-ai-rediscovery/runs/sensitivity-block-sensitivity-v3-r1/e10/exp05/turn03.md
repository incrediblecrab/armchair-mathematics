```lean
namespace FlatChart

private noncomputable def cross {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

private theorem mem_cross {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ cross f x ↔ f (flip x {i}) ≠ f x := by simp [cross]

private theorem cross_cap {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) :
    (cross f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

private theorem commSets {I : Type} (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;> simp [flip, ha, hb]

theorem pair_hits_singleton {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I)
    (cap : sensitivity f ≤ 5) (size : S.card = 5)
    (sing : ∀ j ∈ S, f (flip x {j}) ≠ f x)
    (p q : I) (hq : q ∉ S) (neutral : f (flip x {p}) = f x)
    (mate : f (flip (flip x {p}) {q}) ≠ f x) :
    ∃ j ∈ S, f (flip (flip x {j}) {p}) ≠ f (flip x {j}) := by
  classical
  by_contra! none
  have sub : insert q S ⊆ cross f (flip x {p}) := by
    intro i hi
    apply (mem_cross _ _ _).mpr
    rw [neutral]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact mate
    · rw [commSets x {p} {i}, none i hi]
      exact sing i hi
  have bound := (Finset.card_le_card sub).trans ((cross_cap _ _).trans cap)
  simp [hq, size] at bound

private noncomputable def external {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (j : I) : Finset I :=
  (cross f (flip x {j})).erase j

private theorem external_budget {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I)
    (cap : sensitivity f ≤ 5)
    (sing : ∀ j ∈ S, f (flip x {j}) ≠ f x) :
    (S.biUnion (external f x)).card ≤ S.card * 4 := by
  classical
  have per (j : I) (hj : j ∈ S) : (external f x j).card ≤ 4 := by
    have back : flip (flip x {j}) {j} = x := by
      funext i
      by_cases h : i = j <;> simp [flip, h]
    have mem : j ∈ cross f (flip x {j}) :=
      (mem_cross _ _ _).mpr (by rw [back]; exact (sing j hj).symm)
    have eq := Finset.card_erase_add_one mem
    have le := (cross_cap f (flip x {j})).trans cap
    unfold external
    omega
  calc
    _ ≤ ∑ j ∈ S, (external f x j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ S, 4 := Finset.sum_le_sum per
    _ = _ := by simp

theorem saturated_endpoint_shield {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (S U : Finset I)
    (cap : sensitivity f ≤ 5) (size : S.card = 5) (pairs : U.card = 20)
    (sing : ∀ j ∈ S, f (flip x {j}) ≠ f x)
    (apart : Disjoint U S)
    (mates : ∀ p ∈ U, ∃ q ∉ S, f (flip x {p}) = f x ∧
      f (flip (flip x {p}) {q}) ≠ f x)
    {j i : I} (hj : j ∈ S) (hi : i ∉ U) (hne : i ≠ j) :
    f (flip (flip x {j}) {i}) = f (flip x {j}) := by
  classical
  have sub : U ⊆ S.biUnion (external f x) := by
    intro p hp
    obtain ⟨q, hq, hn, hm⟩ := mates p hp
    obtain ⟨k, hk, hit⟩ := pair_hits_singleton f x S cap size sing p q hq hn hm
    apply Finset.mem_biUnion.mpr
    refine ⟨k, hk, Finset.mem_erase.mpr ⟨?_, (mem_cross _ _ _).mpr hit⟩⟩
    exact fun e => Finset.disjoint_left.mp apart hp (e ▸ hk)
  by_contra hit
  have extra : i ∈ S.biUnion (external f x) :=
    Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_erase.mpr
      ⟨hne, (mem_cross _ _ _).mpr hit⟩⟩
  have le := (Finset.card_le_card (Finset.insert_subset extra sub)).trans
    (external_budget f x S cap sing)
  simp [hi, size, pairs] at le

theorem repair_count_contra (e m r t : ℕ) (he : 8 ≤ e)
    (multiple_budget : m + t ≤ 15) (both_shifts_multiple : 2*r ≤ m)
    (unique_triples_hit_unshielded_pairs : 3*e ≤ t + 3*r) : False := by
  omega

theorem profile_obstruction (a d e h v F m t : ℕ)
    (singles : a ≤ 5) (blocks : a+d+e+h+v = 26)
    (supportSize : a+2*d+3*e+4*h+5*v = 60)
    (gap : 20 ≤ F) (strictGap : a < 5 → 21 ≤ F)
    (flatLocations : F ≤ t + 4*h + 5*v)
    (lossBudget : m+t ≤ 10+a) (pairLoss : 2*d ≤ 4*a+m)
    (fullSingles : a = 5 → 2*d ≤ 4*a)
    (shield : a = 5 → d = 10 → ∃ r : ℕ, 2*r ≤ m ∧ 3*e ≤ t+3*r) :
    False := by
  have hd : d+2*a = 18+h+2*v := by omega
  have he : e+2*h+3*v = 8+a := by omega
  have ha : a = 5 := by
    by_contra ne
    have := strictGap (show a < 5 by omega)
    omega
  have le := fullSingles ha
  have eq : d = 10 := by omega
  obtain ⟨r, hr, htr⟩ := shield ha eq
  exact repair_count_contra e m r t (by omega) (by omega) hr htr

end FlatChart
```
