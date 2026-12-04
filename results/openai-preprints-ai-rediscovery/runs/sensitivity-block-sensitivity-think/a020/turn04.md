```lean
namespace InwardStar

/-- A dimension-independent generating-function bound. A set is counted
whenever *all* its coordinates are sensitive at its flipped endpoint.
In particular, every inclusion-minimal sensitive block is counted. -/
theorem enumerator {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (t : ℝ) (ht : 0 ≤ t)
    (hsmall : 2 * t * (sensitivity f : ℝ) ≤ 1) :
    (1 - 2 * t * (sensitivity f : ℝ)) *
      (∑ B : Finset I, if B ⊆ Finset.univ.filter (fun i : I =>
          f (flip (flip x B) {i}) ≠ f (flip x B))
        then t ^ B.card else 0) ≤ 1 - t * (sensitivity f : ℝ) := by
  classical
  let s := sensitivity f
  let M (y : I → Bool) (i : I) := flip y {i}
  let D (y : I → Bool) := Finset.univ.filter (fun i : I => f (M y i) ≠ f y)
  let mark (y : I → Bool) (B : Finset I) := B ⊆ D (flip y B)
  let u (y : I → Bool) (B : Finset I) : ℝ := if mark y B then t ^ B.card else 0
  let Z (y : I → Bool) := ∑ B : Finset I, u y B
  let E (y : I → Bool) := ∑ B : Finset I, (B.card : ℝ) * u y B
  let G (y : I → Bool) (B : Finset I) := D (flip y B) \ B
  let bad (y : I → Bool) (B : Finset I) :=
    D (flip y B) ∪ B.biUnion (fun j => D (M (flip y B) j))
  change (1 - 2*t*(s:ℝ)) * Z x ≤ 1 - t*(s:ℝ)
  change 2*t*(s:ℝ) ≤ 1 at hsmall
  have non (y : I → Bool) (B : Finset I) : 0 ≤ u y B := by
    dsimp only [u]
    split <;> positivity
  have memD (y : I → Bool) (i : I) : i ∈ D y ↔ f (M y i) ≠ f y := by simp [D]
  have size (y : I → Bool) : (D y).card ≤ s :=
    Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y)
  have stable {y : I → Bool} {i : I} (h : i ∉ D y) : f (M y i) = f y :=
    not_ne_iff.mp fun hh => h ((memD _ _).2 hh)
  have commute (y : I → Bool) (A B : Finset I) :
      flip (flip y A) B = flip (flip y B) A := by
    funext j
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [flip, ha, hb]
  have across (y : I → Bool) (i : I) (B : Finset I) :
      flip (M y i) B = M (flip y B) i := commute y {i} B
  have swap (y : I → Bool) (i j : I) : M (M y i) j = M (M y j) i :=
    commute y {i} {j}
  have guard (y : I → Bool) (B : Finset I) {i : I} (hi : i ∉ bad y B)
      (hm : mark y B) : mark (M y i) B := by
    have hc : i ∉ D (flip y B) := fun h => hi (Finset.mem_union_left _ h)
    intro j hj
    have hn : i ∉ D (M (flip y B) j) := fun h =>
      hi (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, h⟩))
    apply (memD _ _).2
    rw [across, swap (flip y B) i j, stable hn, stable hc]
    exact (memD _ _).1 (hm hj)
  have unionBound (W : I → Finset I) (hw : ∀ i, (W i).card ≤ s) (B : Finset I) :
      (B.biUnion W).card ≤ B.card*s := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert i B hi ih =>
      calc
        ((insert i B).biUnion W).card = (W i ∪ B.biUnion W).card := by simp [hi]
        _ ≤ (W i).card + (B.biUnion W).card := Finset.card_union_le _ _
        _ ≤ s + B.card*s := Nat.add_le_add (hw i) ih
        _ = _ := by simp [hi, Nat.add_mul, Nat.add_comm]
  have cost (y : I → Bool) (B : Finset I) :
      ((bad y B).card : ℝ) ≤ ((B.card:ℝ)+1)*(s:ℝ) := by
    have h : (bad y B).card ≤ (B.card+1)*s := calc
      _ ≤ (D (flip y B)).card + (B.biUnion (fun j => D (M (flip y B) j))).card :=
        Finset.card_union_le _ _
      _ ≤ s + B.card*s := Nat.add_le_add (size _) (unionBound _ (fun j => size _) _)
      _ = _ := by ring
    exact_mod_cast h
  have gate (A : Finset I) (g : I → ℝ) :
      (∑ i, if i ∈ A then g i else 0) = ∑ i ∈ A, g i := by
    have h : Finset.univ.filter (fun i : I => i ∈ A) = A := by ext; simp
    rw [← Finset.sum_filter, h]
  obtain ⟨z, _, peak⟩ := (Finset.univ : Finset (I → Bool)).exists_max_image Z
    ⟨x, Finset.mem_univ _⟩
  let out (B : Finset I) (i : I) := if i ∈ G z B then u (M z i) B else 0
  let F : ℝ := ∑ B : Finset I, ∑ i : I, out B i
  have outNon (B : Finset I) (i : I) : 0 ≤ out B i := by
    dsimp only [out]
    split
    · exact non _ _
    · exact le_rfl
  have drift (B : Finset I) :
      (Fintype.card I:ℝ)*u z B + (∑ i, out B i) ≤
        (∑ i, u (M z i) B) + ((s:ℝ)*((B.card:ℝ)*u z B) + s*u z B) := by
    have each (i : I) : u z B + out B i ≤
        u (M z i) B + (if i ∈ bad z B then u z B else 0) := by
      by_cases hg : i ∈ G z B
      · have hb : i ∈ bad z B := Finset.mem_union_left _ (Finset.mem_sdiff.mp hg).1
        simp [out, hg, hb, add_comm]
      · by_cases hb : i ∈ bad z B
        · simp only [out, if_neg hg, if_pos hb, add_zero]
          exact le_add_of_nonneg_left (non _ _)
        · simp only [out, if_neg hg, if_neg hb, add_zero]
          by_cases hm : mark z B
          · simp [u, hm, guard z B hb hm]
          · calc
              u z B = 0 := by simp [u, hm]
              _ ≤ _ := non _ _
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
    simp only [Finset.sum_add_distrib, gate, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at h
    linarith only [h, mul_le_mul_of_nonneg_right (cost z B) (non z B)]
  have budget : F ≤ (s:ℝ)*E z + s*Z z := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun B _ => drift B)
    have exchange : (∑ B : Finset I, ∑ i, u (M z i) B) = ∑ i, Z (M z i) :=
      Finset.sum_comm
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, exchange] at h
    change (Fintype.card I:ℝ)*Z z + F ≤
      (∑ i, Z (M z i)) + ((s:ℝ)*E z + s*Z z) at h
    have top : (∑ i : I, Z (M z i)) ≤ (Fintype.card I:ℝ)*Z z := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => peak (M z i) (Finset.mem_univ _))
    linarith only [top, h]
  let toggle (i : I) (B : Finset I) := if i ∈ B then B.erase i else insert i B
  have invol (i : I) : Function.Involutive (toggle i) := by
    intro B
    by_cases hi : i ∈ B
    · simp [toggle, hi, Finset.insert_erase hi]
    · simp [toggle, hi]
  let perm (i : I) : Equiv.Perm (Finset I) := ⟨toggle i, toggle i, invol i, invol i⟩
  have reindex (i : I) : (∑ A : Finset I, out (toggle i A) i) = ∑ A, out A i :=
    (perm i).sum_comp (fun A => out A i)
  have peel (A : Finset I) (i : I) :
      (if i ∈ A then u z A else 0) ≤ t*out (toggle i A) i := by
    by_cases hi : i ∈ A
    · by_cases hm : mark z A
      · have ctr : flip (M z i) (A.erase i) = flip z A :=
          _root_.Problem.Problem.N60Repair.shift_erase z A hi
        have back : M (flip z (A.erase i)) i = flip z A :=
          (across z i (A.erase i)).symm.trans ctr
        have del : M (flip z A) i = flip z (A.erase i) := by
          funext j
          by_cases e : j = i
          · subst j; simp [M, flip, hi]
          · simp [M, flip, e]
        have port : i ∈ G z (A.erase i) := by
          refine Finset.mem_sdiff.mpr ⟨(memD _ _).2 ?_, Finset.notMem_erase _ _⟩
          rw [back, ← del]
          exact ((memD _ _).1 (hm hi)).symm
        have small : mark (M z i) (A.erase i) := by
          intro j hj
          change j ∈ D (flip (M z i) (A.erase i))
          rw [ctr]
          exact hm (Finset.mem_of_mem_erase hj)
        simp only [if_pos hi, toggle, out, if_pos port, u, if_pos hm, if_pos small]
        rw [← Finset.card_erase_add_one hi, pow_succ, mul_comm]
      · simp only [if_pos hi]
        calc
          u z A = 0 := by simp [u, hm]
          _ ≤ _ := mul_nonneg ht (outNon _ _)
    · simp only [if_neg hi]
      exact mul_nonneg ht (outNon _ _)
  have entry : E z ≤ t*F := calc
    _ = ∑ A : Finset I, ∑ i : I, if i ∈ A then u z A else 0 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [gate]
      simp
    _ ≤ ∑ A : Finset I, ∑ i : I, t*out (toggle i A) i :=
      Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun i _ => peel A i
    _ = ∑ i : I, t * ∑ A : Finset I, out A i := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, reindex]
    _ = t*F := by
      rw [← Finset.mul_sum]
      exact congrArg (fun r : ℝ => t*r) Finset.sum_comm
  have trivialTerm (B : Finset I) :
      u z B ≤ (if B = ∅ then (1:ℝ) else 0) + (B.card:ℝ)*u z B := by
    by_cases he : B = ∅
    · subst B; simp [u, mark]
    · have hnat : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      have hr : (1:ℝ) ≤ B.card := by exact_mod_cast hnat
      simpa only [if_neg he, zero_add, one_mul] using
        mul_le_mul_of_nonneg_right hr (non z B)
  have low : Z z ≤ 1 + E z := by
    simpa [Z, E, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun B _ => trivialTerm B)
  have h₁ : 0 ≤ 1 - t*(s:ℝ) := by linarith only [hsmall]
  have h₂ : 0 ≤ 1 - 2*t*(s:ℝ) := by linarith only [hsmall]
  nlinarith only [entry, mul_le_mul_of_nonneg_left budget ht,
    mul_le_mul_of_nonneg_left low h₁,
    mul_le_mul_of_nonneg_left (peak x (Finset.mem_univ _)) h₂]

end InwardStar
```
