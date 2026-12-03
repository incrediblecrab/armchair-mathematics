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

section
variable {I : Type} [Fintype I] {p : ℕ} [Fact p.Prime]
variable (A : Off I p) (h : IsOriented (rel A))

theorem direct (i j : I) : A i j ⊆ ball A i j := fun _ hd =>
  Finset.mem_union.mpr (Or.inl hd)

theorem via (i k j : I) : A i k + A k j ⊆ ball A i j := fun _ hd =>
  Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hd⟩))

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

include h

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

theorem small {i j : I} (hxy : (A i j).card ≤ (A j i).card)
    (hxm : (A i j).card ≤ max (A i i).card (A j j).card) : q A i j ≤ 0 := by
  have hc := pair_cap A h i j
  unfold q
  by_cases hx : 0 < (A i j).card
  · have hb := cross_bound A h i j hx
    omega
  · omega

theorem large {i j : I} (hx : max (A i i).card (A j j).card < (A i j).card)
    (hy : max (A i i).card (A j j).card < (A j i).card) :
    q A i i + q A j i ≤ 0 := by
  have hc := pair_cap A h i j
  have hxp : 0 < (A i j).card := by omega
  have hyp : 0 < (A j i).card := by omega
  have hd := return_bound A h i j hxp hyp
  have ho := cross_bound A h j i hyp
  unfold q
  omega

theorem mem_second (a b : I × ZMod p) :
    b ∈ secondNeighbors (rel A) a ↔ b.2 - a.2 ∈ ball A a.1 b.1 \ A a.1 b.1 := by
  classical
  simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, ball, Finset.mem_union, Finset.mem_biUnion]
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

theorem column_layer (i : I) (b : I × ZMod p) :
    (∑ d : ZMod p, Problem.signedNeighbor (rel A) (i,d) b) = q A i b.1 := by
  classical
  let f (z : ZMod p) : ℤ :=
    (if z ∈ A i b.1 then 1 else 0) -
    (if z ∈ ball A i b.1 \ A i b.1 then 1 else 0)
  have e (d : ZMod p) : Problem.signedNeighbor (rel A) (i,d) b = f (b.2 - d) := by
    simp only [Problem.signedNeighbor, f, mem_second A h, firstNeighbors,
      Finset.mem_filter, Finset.mem_univ, true_and, rel]
  have cnt (s : Finset (ZMod p)) :
      (∑ d : ZMod p, if d ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
    have hf : Finset.univ.filter (fun d => d ∈ s) = s := by ext; simp
    simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have sub := direct A i b.1
  have hc := Finset.card_le_card sub
  calc
    _ = ∑ d : ZMod p, f (b.2 - d) := Finset.sum_congr rfl (fun d _ => e d)
    _ = ∑ d : ZMod p, f d := (Equiv.subLeft b.2).sum_comp f
    _ = _ := by
      simp only [f, Finset.sum_sub_distrib, cnt, Finset.card_sdiff_of_subset sub, q]
      omega

theorem good_of_qdual {W : Type} [Fintype W] (π : W → I × ZMod p)
    (hπ : Function.Surjective π) (y : I → ℤ) (hy : ∀ i, 0 ≤ y i)
    (hp : ∃ i, 0 < y i) (hd : ∀ j, (∑ i, y i * q A i j) ≤ 0) :
    ∃ a : W, (firstNeighbors (fun u v => rel A (π u) (π v)) a).card ≤
      (secondNeighbors (fun u v => rel A (π u) (π v)) a).card := by
  classical
  refine Problem.good_of_blowup_dual h hπ (fun b => y b.1) (fun b => hy b.1) ?_ ?_
  · obtain ⟨i, hi⟩ := hp
    exact ⟨(i,0),hi⟩
  · intro j
    simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, column_layer A h] using hd j.1

end

theorem two_dual {p : ℕ} [Fact p.Prime] (A : Off Bool p) (h : IsOriented (rel A)) :
    ∃ y : Bool → ℤ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
      ∀ j, (∑ i, y i * q A i j) ≤ 0 := by
  classical
  have one (i j : Bool) (cover : ∀ k : Bool, k = i ∨ k = j) (hij : q A i j ≤ 0) :
      ∃ y : Bool → ℤ, (∀ k, 0 ≤ y k) ∧ (∃ k, 0 < y k) ∧
        ∀ k, (∑ l, y l * q A l k) ≤ 0 := by
    refine ⟨fun l => if i = l then 1 else 0, ?_, ⟨i, by simp⟩, ?_⟩
    · intro l
      by_cases hl : i = l <;> simp [hl]
    · intro k
      have hs : q A i i ≤ 0 := by
        have hb := self_bound A h i
        unfold q
        omega
      have hk : q A i k ≤ 0 := by
        rcases cover k with e | e
        · simpa only [e] using hs
        · simpa only [e] using hij
      simpa [ite_mul] using hk
  by_cases hx : (A false true).card ≤ max (A false false).card (A true true).card
  · by_cases hxy : (A false true).card ≤ (A true false).card
    · exact one false true (by decide) (small A h hxy hx)
    · apply one true false (by decide)
      apply small A h <;> omega
  · by_cases hy : (A true false).card ≤ max (A false false).card (A true true).card
    · apply one true false (by decide)
      apply small A h <;> omega
    · refine ⟨fun _ => 1, fun _ => (show (0 : ℤ) ≤ 1 by decide),
        ⟨false, (show (0 : ℤ) < 1 by decide)⟩, ?_⟩
      intro j
      cases j
      · have hb := large A h (i := false) (j := true) (by omega) (by omega)
        simpa [Fintype.sum_bool, add_comm] using hb
      · have hb := large A h (i := true) (j := false) (by omega) (by omega)
        simpa [Fintype.sum_bool, add_comm] using hb

theorem two_orbit_blowups {p : ℕ} [Fact p.Prime] (A : Off Bool p) (h : IsOriented (rel A))
    {W : Type} [Fintype W] (π : W → Bool × ZMod p) (hπ : Function.Surjective π) :
    ∃ a : W, (firstNeighbors (fun u v => rel A (π u) (π v)) a).card ≤
      (secondNeighbors (fun u v => rel A (π u) (π v)) a).card := by
  obtain ⟨y, hy, hp, hd⟩ := two_dual A h
  exact good_of_qdual A h π hπ y hy hp hd

end OrbitGap
```
