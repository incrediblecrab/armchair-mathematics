```lean
namespace FourHeavyFold

theorem inversion {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff g s * character s x) = g x := by
  classical
  have kernel (y : Cube ι) : (∑ s : Finset ι, character s y * character s x) =
      if y = x then (2 : ℝ) ^ Fintype.card ι else 0 := by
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
    _ = ((2 : ℝ) ^ Fintype.card ι)⁻¹ * (g x * 2 ^ Fintype.card ι) := by
      rw [Finset.sum_comm, hc]
      simp only [← Finset.mul_sum, kernel]
      simp [mul_ite]
    _ = _ := by field_simp

private theorem offDegree {ι : Type*} [Fintype ι] {g : Cube ι → ℝ}
    {d : ℕ} (hd : fourierDegree g ≤ d) {s : Finset ι} (hs : d < s.card) :
    fourierCoeff g s = 0 := by
  classical
  by_contra hn
  have h : s.card ≤ fourierDegree g := by
    unfold fourierDegree
    apply Finset.le_sup
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  omega

theorem quadratic_gap {ι : Type*} [Fintype ι] (g : Cube ι → ℝ)
    (hd : fourierDegree g ≤ 2) :
    g (fun _ => false) - g (fun _ => true) = 2 * singletonSum g := by
  classical
  calc
    _ = ∑ s : Finset ι, (fourierCoeff g s * character s (fun _ => false) -
        fourierCoeff g s * character s (fun _ => true)) := by
      rw [Finset.sum_sub_distrib, inversion, inversion]
    _ = ∑ s : Finset ι, ∑ i : ι, if s = {i} then 2 * fourierCoeff g {i} else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h
        simp [character, sign] <;> ring
      · have hn (i : ι) : s ≠ {i} := by
          rintro rfl
          simp at h
        by_cases he : s = ∅
        · subst s
          simp [character]
        · by_cases h₂ : s.card = 2
          · norm_num [character, sign, h₂, hn]
          · have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
            have hz := offDegree hd (s := s) (by omega)
            simp [hz, hn]
    _ = _ := by
      rw [Finset.sum_comm]
      simp [singletonSum, Finset.mul_sum]

private abbrev H := Fin 4

private def zchar (s u : Finset H) : ℤ :=
  ∏ i ∈ s, if i ∈ u then (-1 : ℤ) else 1

private theorem char_point (s u : Finset H) :
    character s (QuarticSV.point u) = (zchar s u : ℝ) := by
  unfold character zchar
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i ∈ u <;> simp [QuarticSV.point, sign, h]

private def topRow {R : Type*} [Ring R] (v : Finset H → R) : R :=
  v Finset.univ -
    (v {0,1} + v {0,2} + v {0,3} + v {1,2} + v {1,3} + v {2,3}) +
    2 * (v {0} + v {1} + v {2} + v {3}) - 3 * v ∅

private def boxRow {R : Type*} [Ring R] (i j : H) (v : Finset H → R) : R :=
  v {i,j} - v {i} - v {j} + v ∅

private theorem row_certificate :
    (∀ s : Finset H, s.card ≤ 2 → topRow (zchar s) = 0) ∧
    (∀ (s : Finset H) (i j : H), s.card ≤ 2 → i ≠ j →
      boxRow i j (zchar s) = if s = {i,j} then 4 else 0) := by
  decide +kernel

private theorem rows_of_expansion (v : Finset H → ℤ) (a : Finset H → ℝ)
    (he : ∀ u, (v u : ℝ) = ∑ s, a s * (zchar s u : ℝ))
    (hz : ∀ s : Finset H, 2 < s.card → a s = 0) :
    topRow v = 0 ∧ ∀ i j : H, i ≠ j → ((boxRow i j v : ℤ) : ℝ) = 4 * a {i,j} := by
  classical
  constructor
  · have eq : ((topRow v : ℤ) : ℝ) =
        ∑ s, a s * ((topRow (zchar s) : ℤ) : ℝ) := by
      unfold topRow
      push_cast
      simp only [he, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _
      ring
    have zero : (∑ s, a s * ((topRow (zchar s) : ℤ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      by_cases h : s.card ≤ 2
      · simp [row_certificate.1 s h]
      · simp [hz s (by omega)]
    exact_mod_cast (eq.trans zero)
  · intro i j hij
    calc
      _ = ∑ s, a s * ((boxRow i j (zchar s) : ℤ) : ℝ) := by
        unfold boxRow
        push_cast
        simp only [he, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_eq_single ({i,j} : Finset H)]
        · rw [row_certificate.2 _ i j (by simp [hij]) hij]
          simp <;> ring
        · intro s _ hne
          by_cases h : s.card ≤ 2
          · simp [row_certificate.2 s i j h hij, hne]
          · simp [hz s (by omega)]
        · simp

private theorem four_corner_obstruction (v : Finset H → ℤ)
    (bounds : ∀ u, -1 ≤ v u ∧ v u ≤ 1) (hc : topRow v = 0)
    (hn : ∀ i j : H, i ≠ j → boxRow i j v < 0) : False := by
  have edge (i j : H) (hij : i ≠ j) : boxRow i j v ≤ -1 := by
    have h := hn i j hij
    omega
  have e01 := edge 0 1 (by decide)
  have e02 := edge 0 2 (by decide)
  have e03 := edge 0 3 (by decide)
  have e12 := edge 1 2 (by decide)
  have e13 := edge 1 3 (by decide)
  have e23 := edge 2 3 (by decide)
  unfold topRow at hc
  unfold boxRow at e01 e02 e03 e12 e13 e23
  have half : 2 * v {0} = 1 := by
    linarith only [hc, e01, e02, e03, e12, e13, e23,
      (bounds ∅).1, (bounds Finset.univ).1, (bounds {0,1}).2, (bounds {0,2}).2,
      (bounds {0,3}).2, (bounds {1,2}).2, (bounds {1,3}).2, (bounds {2,3}).2]
  omega

theorem exists_nonlosing_pair {κ : Type*} [Fintype κ]
    (f : Cube κ → Cube (Fin 4) → ℝ) (hf : ∀ y, IsBoolean (f y))
    (hquad : ∀ y, fourierDegree (f y) ≤ 2)
    (haff : ∀ p : Finset (Fin 4), p.card = 2 →
      fourierDegree (fun y => fourierCoeff (f y) p) ≤ 1) :
    ∃ p : Finset (Fin 4), p.card = 2 ∧ 0 ≤ singletonSum (fun y => fourierCoeff (f y) p) := by
  classical
  by_contra! bad
  let lo : Cube κ := fun _ => false
  let hi : Cube κ := fun _ => true
  let bit (z : ℝ) : ℤ := if z = 1 then 1 else 0
  have bit_eq (z : ℝ) (h : z = -1 ∨ z = 1) : ((bit z : ℤ) : ℝ) = (z+1)/2 := by
    rcases h with rfl | rfl <;> norm_num [bit]
  let v (u : Finset H) : ℤ :=
    bit (f lo (QuarticSV.point u)) - bit (f hi (QuarticSV.point u))
  let a (s : Finset H) := (fourierCoeff (f lo) s - fourierCoeff (f hi) s) / 2
  have bounds (u : Finset H) : -1 ≤ v u ∧ v u ≤ 1 := by
    dsimp only [v, bit]
    split_ifs <;> omega
  have repr (u : Finset H) : (v u : ℝ) = ∑ s, a s * (zchar s u : ℝ) := by
    dsimp only [v]
    rw [Int.cast_sub, bit_eq _ (hf lo _), bit_eq _ (hf hi _)]
    have ep := inversion (f lo) (QuarticSV.point u)
    have em := inversion (f hi) (QuarticSV.point u)
    simp only [char_point] at ep em
    calc
      _ = (f lo (QuarticSV.point u) - f hi (QuarticSV.point u)) * (2 : ℝ)⁻¹ := by ring
      _ = _ := by
        rw [← ep, ← em, ← Finset.sum_sub_distrib, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s _
        dsimp only [a]
        ring
  obtain ⟨hc, hb⟩ := rows_of_expansion v a repr (by
    intro s hs
    simp [a, offDegree (hquad lo) hs, offDegree (hquad hi) hs])
  apply four_corner_obstruction v bounds hc
  intro i j hij
  have hp : ({i,j} : Finset H).card = 2 := by simp [hij]
  have gap := quadratic_gap (fun y => fourierCoeff (f y) {i,j})
    ((haff _ hp).trans (by decide : 1 ≤ 2))
  change fourierCoeff (f lo) {i,j} - fourierCoeff (f hi) {i,j} =
    2 * singletonSum (fun y => fourierCoeff (f y) {i,j}) at gap
  have neg : ((boxRow i j v : ℤ) : ℝ) < 0 := by
    rw [hb i j hij]
    dsimp only [a]
    linarith only [gap, bad _ hp]
  exact_mod_cast neg

end FourHeavyFold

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
  -- 35·11 − 128·3 = 1, so the positive shell moment is divisible by 35.
  have div : B true = 35 * (11 * B true - 3 * B false) := by
    linarith only [eq]
  have k : 11 * B true - 3 * B false ≤ 37 := by omega
  have bd : B true ≤ 1295 := by omega
  have bd' : (B true : ℝ) ≤ 1295 := by exact_mod_cast bd
  linarith only [hd, bd']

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
      rcases hf y x with h | h <;> simp_all [b, x, y] <;> norm_num
    rw [bit, ← FourHeavyFold.inversion (f y) x]
    apply Finset.sum_congr rfl
    intro s _
    rw [← FourHeavyFold.inversion (fun z => fourierCoeff (f z) s) y, Finset.sum_mul]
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

private theorem heavy_degree (f : Cube (Fin 8) → Cube (Fin 4) → ℝ)
    (off : ∀ (s : H) (t : L), 22 < 9*s.card + 4*t.card → spectrum f s t = 0)
    (y : Cube (Fin 8)) : fourierDegree (f y) ≤ 2 := by
  classical
  apply degree_cap
  intro s hs
  rw [← FourHeavyFold.inversion (fun z => fourierCoeff (f z) s) y]
  apply Finset.sum_eq_zero
  intro t _
  change spectrum f s t * _ = 0
  rw [off s t (by omega), zero_mul]

/-- In particular, the proposed profile `(3/4, 5/4)` is not realizable:
its weighted sum would be `19/4`, strictly larger than `37/8`. -/
theorem four_eight (f : Cube (Fin 8) → Cube (Fin 4) → ℝ)
    (hf : ∀ y, IsBoolean (f y))
    (off : ∀ (s : H) (t : L), 22 < 9*s.card + 4*t.card → spectrum f s t = 0) :
    3*(∑ i : Fin 4, spectrum f {i} ∅) + 2*(∑ j : Fin 8, spectrum f ∅ {j}) ≤ 37/8 := by
  classical
  have ha (p : H) (hp : p.card = 2) :
      fourierDegree (fun y => fourierCoeff (f y) p) ≤ 1 := by
    apply degree_cap
    intro t ht
    exact off p t (by omega)
  obtain ⟨p, hp, hn⟩ := FourHeavyFold.exists_nonlosing_pair f hf (heavy_degree f off) ha
  linarith only [pair_fold_bound f hf off p hp, hn]

/-- The same support family cannot beat its cost bound at any heavy/light
weight ratio at least `3/2`, including the two-depth ratio `sqrt (1+sqrt 2)`. -/
theorem four_eight_ratio (f : Cube (Fin 8) → Cube (Fin 4) → ℝ)
    (hf : ∀ y, IsBoolean (f y))
    (off : ∀ (s : H) (t : L), 22 < 9*s.card + 4*t.card → spectrum f s t = 0)
    (r : ℝ) (hr : 3/2 ≤ r) :
    r*(∑ i : Fin 4, spectrum f {i} ∅) + (∑ j : Fin 8, spectrum f ∅ {j}) ≤
      Real.sqrt (2*r^2+1) := by
  classical
  have slice (y : Cube (Fin 8)) : singletonSum (f y) ≤ 1 := by
    have h := FourHeavyFold.quadratic_gap (f y) (heavy_degree f off y)
    rcases hf y (fun _ => false) with h₁ | h₁ <;>
      rcases hf y (fun _ => true) with h₂ | h₂ <;> linarith only [h, h₁, h₂]
  let c : ℝ := Fintype.card (Cube (Fin 8))
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube (Fin 8)))
  have he (i : Fin 4) : spectrum f {i} ∅ = c⁻¹ * ∑ y, fourierCoeff (f y) {i} := by
    change fourierCoeff (fun y => fourierCoeff (f y) {i}) ∅ = _
    rw [fourierCoeff, average]
    simp [character, c]
  have heavy : (∑ i : Fin 4, spectrum f {i} ∅) ≤ 1 := by
    calc
      _ = c⁻¹ * ∑ y : Cube (Fin 8), singletonSum (f y) := by
        simp only [he, ← Finset.mul_sum]
        congr 1
        exact Finset.sum_comm
      _ ≤ c⁻¹ * ∑ _y : Cube (Fin 8), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => slice y) (inv_nonneg.mpr hc.le)
      _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hc.ne'
  have sq : (r + 13/16)^2 ≤ 2*r^2 + 1 := by
    nlinarith only [sq_nonneg (r-3/2), hr]
  calc
    _ ≤ r + 13/16 := by
      nlinarith only [four_eight f hf off, mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr heavy)]
    _ = Real.sqrt ((r+13/16)^2) := (Real.sqrt_sq (by linarith only [hr])).symm
    _ ≤ _ := Real.sqrt_le_sqrt sq

end FoldedShell22
```
