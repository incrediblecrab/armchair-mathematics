```lean
open scoped Pointwise

namespace OrbitGap

abbrev Off (I : Type) (p : ℕ) := I → I → Finset (ZMod p)

def rel {I : Type} {p : ℕ} (A : Off I p) (a b : I × ZMod p) : Prop :=
  b.2 - a.2 ∈ A a.1 b.1

def ball {I : Type} [Fintype I] {p : ℕ} (A : Off I p) (i j : I) : Finset (ZMod p) :=
  A i j ∪ Finset.univ.biUnion (fun k => A i k + A k j)

def q {I : Type} [Fintype I] {p : ℕ} (A : Off I p) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (ball A i j).card

variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
variable (A : Off I p) (h : IsOriented (rel A))

theorem direct (i j : I) : A i j ⊆ ball A i j := fun _ hd =>
  Finset.mem_union.mpr (Or.inl hd)

theorem via (i k j : I) : A i k + A k j ⊆ ball A i j := fun _ hd =>
  Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hd⟩))

theorem zero_absent (i : I) : 0 ∉ A i i := by
  simpa [rel] using h.loopless (i, 0)

theorem opposite {i j : I} {d : ZMod p} (hd : d ∈ A i j) : -d ∉ A j i := by
  have e : rel A (i, 0) (j, d) := by simpa [rel] using hd
  simpa [rel] using h.asymmetric e

theorem disj (i j : I) : Disjoint (A i j) (-(A j i)) := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha hn
  obtain ⟨b, hb, rfl⟩ := Finset.mem_neg.mp hn
  exact opposite A h hb ha

theorem pair_cap (i j : I) : (A i j).card + (A j i).card ≤ p := by
  have hu := Finset.card_le_univ (A i j ∪ -(A j i))
  simpa only [ZMod.card, Finset.card_union_of_disjoint (disj A h i j), Finset.card_neg] using hu

theorem self_cap (i : I) : 2 * (A i i).card + 1 ≤ p := by
  have hz : (0 : ZMod p) ∉ A i i ∪ -(A i i) := by
    intro ht
    rcases Finset.mem_union.mp ht with ha | hn
    · exact zero_absent A h i ha
    · obtain ⟨b, hb, he⟩ := Finset.mem_neg.mp hn
      have eb : b = 0 := by simpa using he
      exact zero_absent A h i (eb ▸ hb)
  have hu := Finset.card_le_univ (insert (0 : ZMod p) (A i i ∪ -(A i i)))
  simp [hz, ZMod.card, Finset.card_union_of_disjoint (disj A h i i)] at hu
  omega

theorem self_bound (i : I) : 2 * (A i i).card ≤ (ball A i i).card := by
  let T := insert (0 : ZMod p) (A i i)
  have hT : T.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have ct : T.card = (A i i).card + 1 := by simp [T, zero_absent A h i]
  have sub : T + T ⊆ insert 0 (ball A i i) := by
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hd
    simp only [T, Finset.mem_insert] at hu hv ⊢
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact Or.inl (zero_add _)
    · exact Or.inr (by simpa only [zero_add] using direct A i i hv)
    · exact Or.inr (by simpa only [add_zero] using direct A i i hu)
    · exact Or.inr (via A i i i (Finset.mem_add.mpr ⟨_, hu, _, hv, rfl⟩))
  have hd := ZMod.cauchy_davenport (Fact.out : p.Prime) hT hT
  rw [ct] at hd
  have hl := Finset.card_le_card sub
  have hh := Finset.card_insert_le (0 : ZMod p) (ball A i i)
  have hc := self_cap A h i
  omega

theorem grow {s t b : Finset (ZMod p)} (hz : 0 ∉ s) (ht : t.Nonempty)
    (htb : t ⊆ b) (hst : s + t ⊆ b) :
    min p (s.card + t.card) ≤ b.card := by
  have hs : (insert (0 : ZMod p) s).Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have sub : insert 0 s + t ⊆ b := by
    intro d hd
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hd
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simpa only [zero_add] using htb hv
    · exact hst (Finset.mem_add.mpr ⟨_, hu, _, hv, rfl⟩)
  have hd := ZMod.cauchy_davenport (Fact.out : p.Prime) hs ht
  have hc : (insert 0 s).card = s.card + 1 := by simp [hz]
  rw [hc] at hd
  have hu := Finset.card_le_card sub
  omega

theorem cross_bound (i j : I) (hx : 0 < (A i j).card) :
    min p ((A i j).card + max (A i i).card (A j j).card) ≤ (ball A i j).card := by
  have ht := Finset.card_pos.mp hx
  have ha := grow (zero_absent A h i) ht (direct A i j) (via A i i j)
  have sub : A j j + A i j ⊆ ball A i j := by
    rw [add_comm]
    exact via A i j j
  have hb := grow (zero_absent A h j) ht (direct A i j) sub
  omega

theorem return_bound (i j : I) (hx : 0 < (A i j).card) (hy : 0 < (A j i).card) :
    (A i j).card + (A j i).card - 1 ≤ (ball A i i).card := by
  have hd := ZMod.cauchy_davenport (Fact.out : p.Prime)
    (Finset.card_pos.mp hx) (Finset.card_pos.mp hy)
  have hh := Finset.card_le_card (via A i j i)
  have hc := pair_cap A h i j
  omega

end OrbitGap
```
