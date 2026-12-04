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
  · have H : character s x = sign (x j) * character (s.erase j) x := calc
      character s x = character (insert j (s.erase j)) x :=
        congrArg (fun t => character t x) (Finset.insert_erase hj).symm
      _ = _ := by unfold character; rw [Finset.prod_insert (by simp : j ∉ s.erase j)]
    rw [toggle, if_pos hj, H]
    cases hx : x j <;> simp [sign]
  · simp [toggle, hj, character, Finset.prod_insert]

theorem none_not_mem {ι : Type*} (s : Finset ι) : none ∉ s.map emb := by
  simp [emb]

theorem char_map {ι : Type*} (s : Finset ι) (x : Cube ι) (b : Bool) :
    character (s.map emb) (extend b x) = character s x := by
  simp only [character, Finset.prod_map]
  rfl

theorem char_extra {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : Cube ι) (b : Bool) :
    character (insert none (s.map emb)) (extend b x) = sign b * character s x := by
  change (∏ i ∈ insert none (s.map emb), sign (extend b x i)) = _
  rw [Finset.prod_insert (none_not_mem s)]
  exact congrArg (sign b * ·) (char_map s x b)

theorem rawAverage {α : Type*} (I J : Fintype α) (F : α → ℝ) :
    @average α I F = (@Fintype.card α J : ℝ)⁻¹ * (@Finset.univ α J).sum F := by
  cases Subsingleton.elim I J
  rfl

theorem rawCoeff {ι : Type*} [Fintype ι] (J : Fintype (Cube ι))
    (f : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff f s = (@Fintype.card _ J : ℝ)⁻¹ *
      (@Finset.univ _ J).sum (fun x => f x * character s x) := by
  unfold fourierCoeff
  exact rawAverage _ J (fun x => f x * character s x)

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
    simp [splitCube, add_comm]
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
  rw [rawCoeff inferInstance (folded f j v) s, rawCoeff inferInstance f (s.map emb),
    rawCoeff inferInstance f t, hcard,
    reindex (fun x => f x * character (s.map emb) x), reindex (fun x => f x * character t x)]
  simp only [mul_inv_rev, Finset.sum_add_distrib]
  linear_combination ((Fintype.card (Cube ι) : ℝ)⁻¹ / 2) * hsum

theorem bool_folded {ι : Type*} (f : Cube (Option ι) → ℝ) (hf : IsBoolean f)
    (j : ι) (v : Bool) : IsBoolean (folded f j v) := fun _ => hf _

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
    · rw [toggle, if_pos hj, Finset.card_erase_add_one hj]
      exact h
    · simp [toggle, hj, Finset.card_insert_of_notMem]; omega
  rw [coeff_folded, h₁, vanish_high _ _ h₂, mul_zero, add_zero] at hn
  exact hn rfl

theorem singleton_folded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube (Option ι) → ℝ) (j : ι) (v : Bool) :
    singletonSum (folded f j v) =
      singletonSum f - fourierCoeff f {none} + sign v *
        (fourierCoeff f {none} + ∑ i ∈ Finset.univ.erase j, fourierCoeff f {none, some j, some i}) := by
  have hbase : (∑ i : ι, fourierCoeff f (({i} : Finset ι).map emb)) =
      singletonSum f - fourierCoeff f {none} := by
    simp only [Finset.map_singleton]
    change (∑ i : ι, fourierCoeff f {some i}) = _
    simp [singletonSum, Fintype.sum_option]
  let F (i : ι) := fourierCoeff f (insert none ((toggle {i} j).map emb))
  have hdiag : F j = fourierCoeff f {none} := by simp [F, toggle]
  have hoff : ∑ i ∈ Finset.univ.erase j, F i =
      ∑ i ∈ Finset.univ.erase j, fourierCoeff f {none, some j, some i} := by
    apply Finset.sum_congr rfl
    intro i hi
    have hij := Ne.symm (Finset.mem_erase.mp hi).1
    simp [F, toggle, hij, emb] <;> rfl
  have hsum := Finset.sum_erase_add Finset.univ F (Finset.mem_univ j)
  rw [hoff, hdiag, add_comm] at hsum
  unfold singletonSum at hbase ⊢
  simp only [coeff_folded, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hbase, ← hsum]

end FoldCube

namespace FoldShell

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem shell_split (s : Finset ι) (F : Finset ι → ℤ) :
    ∑ t : Finset ι, F t =
      ∑ a ∈ s.powerset, ∑ b ∈ sᶜ.powerset, F (a ∪ b) := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_bij' (fun p _ => p.1 ∪ p.2) (fun t _ => (t ∩ s, t \ s))
  · simp
  · intro t _
    simp [Finset.subset_iff]
  · rintro ⟨a,b⟩ hp
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have ha' := Finset.mem_powerset.mp ha
    have hb' := Finset.mem_powerset.mp hb
    apply Prod.ext
    · ext i
      have A : i ∈ a → i ∈ s := fun hi => ha' hi
      have B : i ∈ b → i ∉ s := fun hi => Finset.mem_compl.mp (hb' hi)
      simp only [Finset.mem_inter, Finset.mem_union]
      tauto
    · ext i
      have A : i ∈ a → i ∈ s := fun hi => ha' hi
      have B : i ∈ b → i ∉ s := fun hi => Finset.mem_compl.mp (hb' hi)
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
  · intro t _
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · intros
    rfl

private theorem inner_weight (s : Finset ι) (i l : ℕ) :
    (∑ b ∈ s.powerset, if i + b.card = l then (-1 : ℤ)^i else 0) =
      if i ≤ l then (s.card.choose (l-i) : ℤ) * (-1)^i else 0 := by
  by_cases hi : i ≤ l
  · rw [if_pos hi]
    have hh (b : Finset ι) : (i+b.card = l) ↔ (b.card = l-i) := by omega
    simp_rw [hh]
    rw [← Finset.sum_filter]
    have he : s.powerset.filter (fun b => b.card = l-i) = s.powersetCard (l-i) := by
      ext b
      simp [Finset.mem_powersetCard]
    rw [he]
    simp [nsmul_eq_mul, Finset.card_powersetCard]
  · have hh (b : Finset ι) : i+b.card ≠ l := by omega
    simp [hi, hh]

theorem shell_character (s : Finset ι) (l : ℕ) :
    (∑ t : Finset ι, if t.card = l then (-1 : ℤ)^(t ∩ s).card else 0) =
      ∑ j ∈ Finset.range (s.card+1), if j ≤ l then
        (-1 : ℤ)^j * s.card.choose j * (Fintype.card ι - s.card).choose (l-j) else 0 := by
  rw [shell_split s (fun t => if t.card = l then (-1 : ℤ)^(t ∩ s).card else 0)]
  calc
    _ = ∑ a ∈ s.powerset, ∑ b ∈ sᶜ.powerset,
        if a.card + b.card = l then (-1 : ℤ)^a.card else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      have A := Finset.mem_powerset.mp ha
      have B := Finset.mem_powerset.mp hb
      have dis : Disjoint a b := Finset.disjoint_left.mpr
        (fun i hi hj => (Finset.mem_compl.mp (B hj)) (A hi))
      have inter : (a ∪ b) ∩ s = a := by
        ext i
        have h₁ : i ∈ a → i ∈ s := fun h => A h
        have h₂ : i ∈ b → i ∉ s := fun h => Finset.mem_compl.mp (B h)
        simp only [Finset.mem_inter, Finset.mem_union]
        tauto
      simp only [Finset.card_union_of_disjoint dis, inter]
    _ = ∑ j ∈ Finset.range (s.card+1), s.card.choose j •
        (if j ≤ l then ((sᶜ).card.choose (l-j) : ℤ) * (-1)^j else 0) := by
      simp_rw [inner_weight]
      exact Finset.sum_powerset_apply_card _ 
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ l <;> simp [hj, Finset.card_compl, nsmul_eq_mul] <;> ring

end FoldShell
```
