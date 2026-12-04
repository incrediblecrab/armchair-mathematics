```lean
namespace TrianglePacking

noncomputable def upCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∉ S ∧ g (insert i S) ≠ g S

noncomputable def downCross {I : Type} [Fintype I]
    (g : Finset I → Bool) (S : Finset I) : Finset I :=
  Finset.univ.filter fun i => i ∈ S ∧ g (S.erase i) ≠ g S

private noncomputable def pull {I J : Type} (A : Finset I) (e : I → J)
    (S : Finset J) : Finset I :=
  A.filter fun i => e i ∈ S

private theorem pull_cross {I J : Type} [Fintype I] [Fintype J]
    (A : Finset I) (e : I → J) (he : Set.InjOn e (↑A : Set I))
    (g : Finset I → Bool) (S : Finset J) :
    (upCross (g ∘ pull A e) S).card ≤ (upCross g (pull A e S)).card ∧
    (downCross (g ∘ pull A e) S).card ≤ (downCross g (pull A e S)).card := by
  classical
  have hout (x : J) (hx : x ∉ A.image e) :
      pull A e (insert x S) = pull A e S ∧ pull A e (S.erase x) = pull A e S := by
    have hne (i : I) (hi : i ∈ A) : e i ≠ x :=
      fun h => hx (Finset.mem_image.mpr ⟨i, hi, h⟩)
    constructor <;> ext i <;> by_cases hi : i ∈ A
    all_goals first | simp [pull, hi, hne i hi] | simp [pull, hi]
  have hin (i : I) (hi : i ∈ A) :
      pull A e (insert (e i) S) = insert i (pull A e S) ∧
      pull A e (S.erase (e i)) = (pull A e S).erase i := by
    have heq (j : I) (hj : j ∈ A) : e j = e i ↔ j = i :=
      ⟨fun h => he hj hi h, congrArg e⟩
    have hne (j : I) (hj : j ∉ A) : j ≠ i := by
      rintro rfl
      exact hj hi
    constructor <;> ext j <;> by_cases hj : j ∈ A
    all_goals first | simp [pull, hj, heq j hj] | simp [pull, hj, hne j hj]
  constructor
  · suffices H : upCross (g ∘ pull A e) S ⊆ (upCross g (pull A e S)).image e from
      (Finset.card_le_card H).trans Finset.card_image_le
    intro x hx
    obtain ⟨_, hxs, hdiff⟩ := Finset.mem_filter.mp hx
    change g (pull A e (insert x S)) ≠ g (pull A e S) at hdiff
    by_cases hm : x ∈ A.image e
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · simp [pull, hxs]
      · rwa [← (hin i hi).1]
    · exact False.elim (hdiff (congrArg g (hout x hm).1))
  · suffices H : downCross (g ∘ pull A e) S ⊆ (downCross g (pull A e S)).image e from
      (Finset.card_le_card H).trans Finset.card_image_le
    intro x hx
    obtain ⟨_, hxs, hdiff⟩ := Finset.mem_filter.mp hx
    change g (pull A e (S.erase x)) ≠ g (pull A e S) at hdiff
    by_cases hm : x ∈ A.image e
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · simp [pull, hi, hxs]
      · rwa [← (hin i hi).2]
    · exact False.elim (hdiff (congrArg g (hout x hm).2))

def pairSlots {m : ℕ} (j : Fin m) : Finset (Fin m × Fin 2) :=
  ({j} : Finset (Fin m)) ×ˢ Finset.univ

/-- Restrict to disjoint blocks of size at most two and pad each to a
    pair. The resulting labeling need not be invariant under any swap.
    The two directional counts decrease separately, so all positive
    input weights and both output-dependent budgets are preserved. -/
theorem disjoint_pair_projection {I : Type} [Fintype I] {m : ℕ} (j₀ : Fin m)
    (B : Fin m → Finset I) (hd : ∀ j k, j ≠ k → Disjoint (B j) (B k))
    (hsize : ∀ j, (B j).card ≤ 2) :
    ∃ π : Finset (Fin m × Fin 2) → Finset I,
      π ∅ = ∅ ∧ (∀ j, π (pairSlots j) = B j) ∧
      ∀ (g : Finset I → Bool) S,
        (upCross (g ∘ π) S).card ≤ (upCross g (π S)).card ∧
        (downCross (g ∘ π) S).card ≤ (downCross g (π S)).card := by
  classical
  let code (j : Fin m) (i : ↥(B j)) : Fin 2 :=
    Fin.castLE (show Fintype.card ↥(B j) ≤ 2 by simpa using hsize j)
      (Fintype.equivFin _ i)
  have hc (j : Fin m) : Function.Injective (code j) := by
    intro a b hab
    apply (Fintype.equivFin _).injective
    apply Fin.ext
    exact congrArg Fin.val hab
  have unique {i : I} {j k : Fin m} (hj : i ∈ B j) (hk : i ∈ B k) : j = k := by
    by_contra h
    exact Finset.disjoint_left.mp (hd j k h) hj hk
  let A := Finset.univ.biUnion B
  have hA {i : I} : i ∈ A ↔ ∃ j, i ∈ B j := by simp [A]
  let e (i : I) : Fin m × Fin 2 :=
    if h : ∃ j, i ∈ B j then (h.choose, code h.choose ⟨i, h.choose_spec⟩)
    else (j₀, 0)
  have he {i : I} {j : Fin m} (hi : i ∈ B j) : e i = (j, code j ⟨i, hi⟩) := by
    have h : ∃ k, i ∈ B k := ⟨j, hi⟩
    dsimp only [e]
    rw [dif_pos h]
    have hk := unique h.choose_spec hi
    cases hk
    rfl
  have hinj : Set.InjOn e (↑A : Set I) := by
    intro a ha b hb hab
    obtain ⟨j, hj⟩ := hA.mp ha
    obtain ⟨k, hk⟩ := hA.mp hb
    rw [he hj, he hk] at hab
    have hjk : j = k := congrArg Prod.fst hab
    subst k
    exact congrArg Subtype.val (hc j (congrArg Prod.snd hab))
  refine ⟨pull A e, by simp [pull], ?_, pull_cross A e hinj⟩
  intro j
  ext i
  by_cases hi : i ∈ A
  · obtain ⟨k, hk⟩ := hA.mp hi
    by_cases hkj : k = j
    · subst k
      simp [pull, pairSlots, hi, he hk, hk]
    · have hnot : i ∉ B j := fun hj => hkj (unique hk hj)
      simp [pull, pairSlots, hi, he hk, hkj, hnot]
  · have hnot : i ∉ B j := fun hj => hi (hA.mpr ⟨j, hj⟩)
    simp [pull, hi, hnot]

end TrianglePacking
```
