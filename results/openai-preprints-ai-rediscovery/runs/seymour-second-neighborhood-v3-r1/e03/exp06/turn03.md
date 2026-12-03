```lean
namespace UniformFive

abbrev G := ZMod 5
def walk (A D : Finset G) : Finset G :=
  A.biUnion (fun x => D.image (fun d => x + d))

def step : Bool → G
  | false => 1
  | true => 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_rep : ∀ A : Finset G, A.card = 2 →
    ∃ c : Bool, ∃ a : G, A = {a, a + step c} := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pair_growth : ∀ A D : Finset G, A.card = 2 → D.card = 2 →
    3 ≤ (walk A D).card := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem aligned : ∀ (s a b : G), s ≠ 0 → ∀ D : Finset G, D.card = 2 →
    ((walk {a, a+s} D) \ {b, b+s}).card ≤ 1 → b-a ∈ D := by decide

theorem deficit_budget {K : Type} [Fintype K] [Nontrivial K]
    (A T : K → Finset G) (D : K → K → Finset G)
    (hA : ∀ i, (A i).card = 2)
    (hD : ∀ i j, i ≠ j → (D i j).card = 2)
    (hT : ∀ i j, i ≠ j → walk (A i) (D i j) \ A j ⊆ T j)
    (hor : ∀ i j, i ≠ j → ∀ x ∈ D i j, -x ∉ D j i) :
    ∑ j, (2 - (T j).card) ≤ 2 := by
  classical
  choose c a ha using fun i => pair_rep (A i) (hA i)
  let B := Finset.univ.filter (fun j => (T j).card ≤ 1)
  have force (i j : K) (hij : i ≠ j) (hj : j ∈ B) (hc : c i = c j) :
      a j - a i ∈ D i j := by
    have ht := (Finset.card_le_card (hT i j hij)).trans (Finset.mem_filter.mp hj).2
    rw [ha i, ha j, ← hc] at ht
    exact aligned (step (c i)) (a i) (a j) (by cases c i <;> decide)
      (D i j) (hD i j hij) ht
  have inj : Set.InjOn c (B : Set K) := by
    intro i hi j hj hc
    by_contra hij
    exact hor i j hij _ (force i j hij hj hc)
      (by simpa only [neg_sub] using force j i hij.symm hi hc.symm)
  have small : B.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn inj]
    exact (Finset.card_le_univ _).trans (by decide)
  have pos (j : K) : 1 ≤ (T j).card := by
    obtain ⟨i, hij⟩ := exists_ne j
    have grow := pair_growth (A i) (D i j) (hA i) (hD i j hij)
    have incl : walk (A i) (D i j) ⊆ A j ∪ T j := by
      intro x hx
      by_cases h : x ∈ A j
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (hT i j hij (Finset.mem_sdiff.mpr ⟨hx,h⟩))
    have cap := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
    rw [hA j] at cap
    omega
  calc
    _ ≤ ∑ j : K, if (T j).card ≤ 1 then 1 else 0 := by
      apply Finset.sum_le_sum
      intro j _
      have := pos j
      split <;> omega
    _ = B.card := by rw [← Finset.sum_filter]; simp [B]
    _ ≤ 2 := small

end UniformFive
```
