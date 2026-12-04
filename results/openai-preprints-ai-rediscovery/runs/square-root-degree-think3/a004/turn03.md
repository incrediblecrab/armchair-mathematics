```lean
namespace FoldedShell22

private abbrev H := Finset (Fin 4)
private abbrev L := Finset (Fin 8)

private def wal {ι : Type*} [DecidableEq ι] (s u : Finset ι) : ℤ :=
  ∏ i ∈ s, if i ∈ u then (-1 : ℤ) else 1

private def synced (p u : H) : Bool :=
  decide (p ⊆ u ∨ Disjoint p u)

private def layer (p u : H) : Fin 4 :=
  ⟨((u \ p).card + (if p ⊆ u then 1 else 0)) % 4, by omega⟩

private def posRow (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 3 then 10 else
  if i = 0 ∧ j = 4 then 1 else
  if i = 1 ∧ j = 1 then 10 else
  if i = 1 ∧ j = 2 then 5 else
  if i = 1 ∧ j = 8 then -10 else 0

private def weight (dual : Bool) (i j : ℕ) : ℤ :=
  if dual then posRow i j - posRow (3-i) (8-j)
  else 3*(3-2*(i : ℤ)) + 2*(8-2*(j : ℤ))

private def kernel (dual : Bool) (p u : H) (v : L) : ℤ :=
  if synced p u then weight dual (layer p u).val v.card else 0

private def scale (dual : Bool) : ℤ := if dual then 560 else 2048

private def mult (p s : H) (k : ℕ) : ℤ :=
  (if s.card = 1 ∧ k = 0 then 3 else 0) +
  (if s = ∅ ∧ k = 1 then 2 else 0) +
  (if s = p ∧ k = 1 then 2 else 0)

private def lightCode (d : Bool) (i : Fin 4) (k : ℕ) : ℤ :=
  ∑ j : Fin 9, weight d i.val j.val * Quintic14Triple.kw 8 k j.val

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem light_check : ∀ (d : Bool) (i : Fin 4) (t : L),
    (∑ v : L, weight d i.val v.card * wal t v) = lightCode d i t.card := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem heavy_check : ∀ (d : Bool) (p s : H) (k : Fin 9), p.card = 2 →
    9*s.card + 4*k.val ≤ 22 →
    (∑ u : H, wal s u * (if synced p u then lightCode d (layer p u) k.val else 0)) =
      scale d * mult p s k.val := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem mass_check : ∀ p : H, p.card = 2 →
    (∀ d : Bool, (∑ u : H, ∑ v : L, kernel d p u v) = 0) ∧
    (∑ u : H, ∑ v : L, max 0 (kernel true p u v)) ≤ 1320 := by
  decide +kernel

private def response (d : Bool) (p s : H) (t : L) : ℤ :=
  ∑ u : H, wal s u * ∑ v : L, kernel d p u v * wal t v

private theorem response_eq (d : Bool) (p s : H) (t : L) (hp : p.card = 2)
    (ht : 9*s.card + 4*t.card ≤ 22) :
    response d p s t = scale d * mult p s t.card := by
  have hc : t.card ≤ 8 := by simpa using t.card_le_univ
  let k : Fin 9 := ⟨t.card, by omega⟩
  refine Eq.trans ?_ (heavy_check d p s k hp ht)
  unfold response
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : synced p u = true
  · simp [kernel, h, light_check, k]
  · simp [kernel, h]

private def action (d : Bool) (p : H) (v : H → L → ℝ) : ℝ :=
  ∑ u, ∑ t, (kernel d p u t : ℝ) * v u t

private theorem act_sum {α : Type*} [Fintype α] (d : Bool) (p : H)
    (F : α → H → L → ℝ) :
    action d p (fun u v => ∑ i, F i u v) = ∑ i, action d p (F i) := by
  classical
  unfold action
  calc
    _ = ∑ u : H, ∑ i : α, ∑ v : L, (kernel d p u v : ℝ) * F i u v := by
      apply Finset.sum_congr rfl
      intro u _
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem act_term (d : Bool) (p s : H) (t : L) (c : ℝ) :
    action d p (fun u v => c * ((wal s u : ℝ) * (wal t v : ℝ))) =
      c * (response d p s t : ℝ) := by
  unfold action response
  push_cast
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem sum_one {ι : Type*} [Fintype ι] (g : Finset ι → ℝ) :
    (∑ s : Finset ι, if s.card = 1 then g s else 0) = ∑ i, g {i} := by
  classical
  calc
    _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then g {i} else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        simp
      · have hn (i : ι) : s ≠ {i} := by rintro rfl; simp at h
        simp [h, hn]
    _ = _ := by rw [Finset.sum_comm]; simp

private def foldedGain (a : H → L → ℝ) (p : H) : ℝ :=
  3*(∑ i : Fin 4, a {i} ∅) + 2*((∑ j : Fin 8, a ∅ {j}) + ∑ j : Fin 8, a p {j})

private theorem extract (a : H → L → ℝ) (p : H) :
    (∑ s, ∑ t, a s t * (mult p s t.card : ℝ)) = foldedGain a p := by
  classical
  have point (s : H) (t : L) : a s t * (mult p s t.card : ℝ) =
      (if t = ∅ then 3 * (if s.card = 1 then a s ∅ else 0) else 0) +
      (if s = ∅ then (2 : ℝ) else 0) * (if t.card = 1 then a ∅ t else 0) +
      (if s = p then (2 : ℝ) else 0) * (if t.card = 1 then a p t else 0) := by
    by_cases h : s.card = 1 <;> by_cases e : s = ∅ <;> by_cases k : s = p <;>
      by_cases z : t = ∅ <;> by_cases o : t.card = 1 <;>
      simp_all [mult, Finset.card_eq_zero] <;> ring
  simp only [point, Finset.sum_add_distrib]
  simp [foldedGain, ← Finset.mul_sum, ite_mul, sum_one] <;> ring

/-- On any equal-heavy-pair fold of a 4+8 table, the shell dual gives
`280 G ≤ 1320`. The integer cube moment also gives `1024 G ∈ ℤ`, so
in fact `8 G ∈ ℤ` and the upper bound rounds down to `37/8`. -/
private theorem fold_bound (p : H) (hp : p.card = 2) (a : H → L → ℝ)
    (off : ∀ s t, 22 < 9*s.card + 4*t.card → a s t = 0)
    (b : H → L → ℤ) (hb : ∀ u v, b u v = 0 ∨ b u v = 1)
    (repr : ∀ u v, 2 * (b u v : ℝ) - 1 =
      ∑ s, ∑ t, a s t * ((wal s u : ℝ) * (wal t v : ℝ))) :
    foldedGain a p ≤ 37/8 := by
  classical
  let B (d : Bool) : ℤ := ∑ u, ∑ v, kernel d p u v * b u v
  let F (u : H) (v : L) : ℝ := 2 * (b u v : ℝ) - 1
  have hB (d : Bool) : action d p F = 2*(B d : ℝ) := by
    calc
      _ = 2*(B d : ℝ) - ((∑ u, ∑ v, kernel d p u v : ℤ) : ℝ) := by
        dsimp only [action, B, F]
        push_cast
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [(mass_check p hp).1 d]; simp
  have hA (d : Bool) : action d p F = (scale d : ℝ) * foldedGain a p := by
    have eqF : F = fun u v => ∑ s, ∑ t, a s t * ((wal s u : ℝ) * (wal t v : ℝ)) :=
      funext fun u => funext fun v => repr u v
    rw [eqF]
    simp_rw [act_sum, act_term]
    rw [← extract]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : 9*s.card + 4*t.card ≤ 22
    · rw [response_eq d p s t hp h, Int.cast_mul]
      ring
    · simp [off s t (by omega)]
  have cap : B true ≤ 1320 := by
    refine le_trans ?_ (mass_check p hp).2
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    rcases hb u v with h | h <;> simp [h]
  have hd := (hB true).symm.trans (hA true)
  have hr := (hB false).symm.trans (hA false)
  norm_num [scale] at hd hr
  have cross : (1024 : ℝ)*(B true : ℝ) = 280*(B false : ℝ) := by
    linarith only [hd, hr]
  have eq : 1024 * B true = 280 * B false := by exact_mod_cast cross
  -- 128·26 = 1 (mod 35).
  have div : B true = 35 * (26 * B false - 95 * B true) := by
    linarith only [eq]
  have k : 26 * B false - 95 * B true ≤ 37 := by omega
  have bd : B true ≤ 1295 := by omega
  have bd' : (B true : ℝ) ≤ 1295 := by exact_mod_cast bd
  linarith only [hd, bd']

private theorem inversion {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff g s * character s x) = g x := by
  classical
  have K (y : Cube ι) : (∑ s : Finset ι, character s y * character s x) =
      if y = x then (2 : ℝ)^Fintype.card ι else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have bit (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
            cases hx : x i <;> norm_num [sign, hx]
          simp [bit]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! he
            exact h (funext he)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2 ^ Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ s : Finset ι, ∑ y : Cube ι, g y * (character s y * character s x) := by
      simp only [fourierCoeff, average, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    _ = ((2 : ℝ)^Fintype.card ι)⁻¹ * (g x * 2^Fintype.card ι) := by
      rw [Finset.sum_comm, hc]
      simp only [← Finset.mul_sum, K]
      simp [mul_ite]
    _ = _ := by field_simp

private theorem point_char {ι : Type*} [DecidableEq ι] (s u : Finset ι) :
    character s (QuarticSV.point u) = (wal s u : ℝ) := by
  unfold character wal
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ u <;> simp [QuarticSV.point, sign, h]

noncomputable def spectrum (f : Cube (Fin 8) → Cube (Fin 4) → ℝ) (s : H) (t : L) : ℝ :=
  fourierCoeff (fun y => fourierCoeff (f y) s) t

theorem pair_fold_bound (f : Cube (Fin 8) → Cube (Fin 4) → ℝ)
    (hf : ∀ y, IsBoolean (f y))
    (off : ∀ (s : H) (t : L), 22 < 9*s.card + 4*t.card → spectrum f s t = 0)
    (p : H) (hp : p.card = 2) :
    3*(∑ i : Fin 4, spectrum f {i} ∅) +
      2*((∑ j : Fin 8, spectrum f ∅ {j}) + singletonSum (fun y => fourierCoeff (f y) p))
      ≤ 37/8 := by
  classical
  let b (u : H) (v : L) : ℤ :=
    if f (QuarticSV.point v) (QuarticSV.point u) = 1 then 1 else 0
  apply fold_bound p hp (spectrum f) off b
  · intro u v
    dsimp [b]
    split_ifs <;> simp
  · intro u v
    let x := QuarticSV.point u
    let y := QuarticSV.point v
    have bit : 2 * (b u v : ℝ) - 1 = f y x := by
      rcases hf y x with h | h <;> simp_all [b, x, y]
    rw [bit, ← inversion (f y) x]
    apply Finset.sum_congr rfl
    intro s _
    rw [← inversion (fun z => fourierCoeff (f z) s) y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    simp only [x, y, point_char, spectrum]
    ring

private theorem degree_cap {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (d : ℕ)
    (off : ∀ s : Finset ι, d < s.card → fourierCoeff g s = 0) : fourierDegree g ≤ d := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s hs
  by_contra! h
  exact (Finset.mem_filter.mp hs).2 (off s h)

theorem four_eight (f : Cube (Fin 8) → Cube (Fin 4) → ℝ)
    (hf : ∀ y, IsBoolean (f y))
    (off : ∀ (s : H) (t : L), 22 < 9*s.card + 4*t.card → spectrum f s t = 0) :
    3*(∑ i : Fin 4, spectrum f {i} ∅) + 2*(∑ j : Fin 8, spectrum f ∅ {j}) ≤ 37/8 := by
  classical
  have hq (y : Cube (Fin 8)) : fourierDegree (f y) ≤ 2 := by
    apply degree_cap
    intro s hs
    rw [← inversion (fun z => fourierCoeff (f z) s) y]
    apply Finset.sum_eq_zero
    intro t _
    change spectrum f s t * _ = 0
    rw [off s t (by omega), zero_mul]
  have ha (p : H) (hp : p.card = 2) :
      fourierDegree (fun y => fourierCoeff (f y) p) ≤ 1 := by
    apply degree_cap
    intro t ht
    exact off p t (by omega)
  obtain ⟨p, hp, hn⟩ := FourHeavyFold.exists_nonlosing_pair f hf hq ha
  linarith only [pair_fold_bound f hf off p hp, hn]

end FoldedShell22
```
