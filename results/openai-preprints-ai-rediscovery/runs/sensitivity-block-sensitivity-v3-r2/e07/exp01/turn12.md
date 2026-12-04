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

private theorem mem_pairSlots {m : ℕ} {j k : Fin m} {z : Fin 2} :
    (k, z) ∈ pairSlots j ↔ k = j := by
  constructor
  · intro h
    exact Finset.mem_singleton.mp (Finset.mem_product.mp h).1
  · intro h
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h, Finset.mem_univ _⟩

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
    exact Fin.ext (congrArg (fun z : Fin 2 => z.val) hab)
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
    simp only [pull, Finset.mem_filter, hi, true_and, he hk, mem_pairSlots]
    exact ⟨fun h => h ▸ hk, fun hj => unique hk hj⟩
  · have hnot : i ∉ B j := fun hj => hi (hA.mpr ⟨j, hj⟩)
    simp [pull, hi, hnot]

def capThree {I : Type} [Fintype I] (g : Finset I → Bool) (p q : ℕ) : Prop :=
  ∀ S, q * (upCross g S).card + p * (downCross g S).card ≤
    if g S = true then 3 * p else 3 * q

/-- Each profile contains a common fourteen-bit subinstance: retain one
    accepting block of size at most two per selected group. No invariance
    of the original or restricted labeling under swaps is required. -/
theorem seven_pair_subinstance {I : Type} [Fintype I] {h p t : ℕ}
    (hmass : 2 * h + 2 * p + 3 * t = 19)
    (g : Finset I → Bool) (g0 : g ∅ = false)
    (G : Fin (h + p + t) → Finset I)
    (hd : ∀ j k, j ≠ k → Disjoint (G j) (G k))
    (ha : ∀ j, ∃ B : Finset I, B ⊆ G j ∧ B.card ≤ 2 ∧ g B = true) :
    ∃ F : Finset (Fin 7 × Fin 2) → Bool,
      F ∅ = false ∧ (∀ j, F (pairSlots j) = true) ∧
      ∀ a b : ℕ, capThree g a b → capThree F a b := by
  classical
  have hseven : 7 ≤ h + p + t := by omega
  let idx : Fin 7 → Fin (h + p + t) := Fin.castLE hseven
  have hinj : Function.Injective idx := by
    intro j k he
    exact Fin.ext (congrArg (fun z : Fin (h + p + t) => z.val) he)
  choose B hsub hsize htrue using ha
  have hdis (j k : Fin 7) (hjk : j ≠ k) : Disjoint (B (idx j)) (B (idx k)) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp (hd _ _ (fun he => hjk (hinj he)))
      (hsub (idx j) hi) (hsub (idx k) hj)
  obtain ⟨π, hπ₀, hπ, hc⟩ :=
    disjoint_pair_projection (0 : Fin 7) (fun j => B (idx j)) hdis (fun j => hsize (idx j))
  refine ⟨g ∘ π, by simpa only [Function.comp_apply, hπ₀] using g0, ?_, ?_⟩
  · intro j
    simpa only [Function.comp_apply, hπ] using htrue (idx j)
  · intro a b hab S
    obtain ⟨hu, hd'⟩ := hc g S
    exact (Nat.add_le_add (Nat.mul_le_mul_left b hu) (Nat.mul_le_mul_left a hd')).trans
      (hab (π S))

end TrianglePacking
```
