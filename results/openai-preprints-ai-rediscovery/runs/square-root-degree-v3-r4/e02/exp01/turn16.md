```lean
namespace FoldCube

def extend {ι : Type*} (b : Bool) (x : Cube ι) : Cube (Option ι)
  | none => b
  | some i => x i

def splitCube {ι : Type*} : Cube (Option ι) ≃ Cube ι × Bool where
  toFun x := (fun i => x (some i), x none)
  invFun p := extend p.2 p.1
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := by cases p; rfl

def emb {ι : Type*} : ι ↪ Option ι := ⟨some, fun _ _ h => Option.some.inj h⟩

def toggle {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) : Finset ι :=
  if j ∈ s then s.erase j else insert j s

def folded {ι : Type*} (f : Cube (Option ι) → ℝ) (j : ι) (v : Bool) (x : Cube ι) : ℝ :=
  f (extend (if v then !(x j) else x j) x)

theorem char_toggle {ι : Type*} [DecidableEq ι] (s : Finset ι) (j : ι) (x : Cube ι) :
    character (toggle s j) x = sign (x j) * character s x := by
  by_cases hj : j ∈ s
  · have H : character s x = sign (x j) * character (s.erase j) x := by
      conv_lhs => rw [← Finset.insert_erase hj]
      simp [character, Finset.prod_insert]
    rw [toggle, if_pos hj, H]
    cases hx : x j <;> simp [sign]
  · simp [toggle, hj, character, Finset.prod_insert]

theorem none_not_mem {ι : Type*} (s : Finset ι) : none ∉ s.map emb := by
  simp [emb]

theorem char_map {ι : Type*} (s : Finset ι) (x : Cube ι) (b : Bool) :
    character (s.map emb) (extend b x) = character s x := by
  simp [character, emb, extend]

theorem char_extra {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : Cube ι) (b : Bool) :
    character (insert none (s.map emb)) (extend b x) = sign b * character s x := by
  change (∏ i ∈ insert none (s.map emb), sign (extend b x i)) = _
  rw [Finset.prod_insert (none_not_mem s)]
  exact congrArg (sign b * ·) (char_map s x b)

theorem coeff_folded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube (Option ι) → ℝ) (j : ι) (v : Bool) (s : Finset ι) :
    fourierCoeff (folded f j v) s =
      fourierCoeff f (s.map emb) + sign v * fourierCoeff f (insert none ((toggle s j).map emb)) := by
  classical
  have reindex (F : Cube (Option ι) → ℝ) :
      ∑ y, F y = ∑ x : Cube ι, (F (extend false x) + F (extend true x)) := by
    rw [← (splitCube (ι := ι)).symm.sum_comp F, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp [Fintype.sum_bool, splitCube, add_comm]
  have hcard : (Fintype.card (Cube (Option ι)) : ℝ) = 2 * (Fintype.card (Cube ι) : ℝ) := by
    rw [Fintype.card_congr (splitCube (ι := ι))]
    simp [mul_comm]
  let t := insert none ((toggle s j).map emb)
  have key (x : Cube ι) : 2 * (folded f j v x * character s x) =
      (f (extend false x) * character (s.map emb) (extend false x) +
        f (extend true x) * character (s.map emb) (extend true x)) +
      sign v * (f (extend false x) * character t (extend false x) +
        f (extend true x) * character t (extend true x)) := by
    simp only [t, char_map, char_extra, char_toggle]
    cases v <;> cases hx : x j <;> simp [folded, hx, sign] <;> ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => key x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  change fourierCoeff _ s = fourierCoeff f _ + sign v * fourierCoeff f t
  simp only [fourierCoeff, average, reindex, hcard, mul_inv_rev, Finset.sum_add_distrib]
  linear_combination ((Fintype.card (Cube ι) : ℝ)⁻¹ / 2) * hsum

theorem bool_folded {ι : Type*} (f : Cube (Option ι) → ℝ) (hf : IsBoolean f)
    (j : ι) (v : Bool) : IsBoolean (folded f j v) :=
  fun x => hf _

theorem anti_folded {ι : Type*} (f : Cube (Option ι) → ℝ)
    (hf : ∀ x, f (fun i => !(x i)) = -f x) (j : ι) (v : Bool) (x : Cube ι) :
    folded f j v (fun i => !(x i)) = -folded f j v x := by
  unfold folded
  rw [← hf]
  congr 1
  funext i
  cases i <;> cases v <;> rfl

theorem vanish_high {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (s : Finset ι) (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hm : s ∈ (Finset.univ.filter fun z : Finset ι => fourierCoeff f z ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  exact h.not_ge (Finset.le_sup (f := Finset.card) hm)

theorem degree_folded {ι : Type*} [Fintype ι] (f : Cube (Option ι) → ℝ) (j : ι) (v : Bool) :
    fourierDegree (folded f j v) ≤ fourierDegree f := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  by_contra! h
  have h₁ := vanish_high f (s.map emb) (by simpa using h)
  have h₂ : fourierDegree f < (insert none ((toggle s j).map emb)).card := by
    rw [Finset.card_insert_of_notMem (none_not_mem _), Finset.card_map]
    by_cases hj : j ∈ s
    · simpa [toggle, hj, Finset.card_erase_add_one hj] using h
    · simp [toggle, hj, Finset.card_insert_of_notMem, h]; omega
  rw [coeff_folded, h₁, vanish_high _ _ h₂, mul_zero, add_zero] at hn
  exact hn rfl

end FoldCube
```
