```lean
namespace ParityCompletion

noncomputable def part {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (U : Finset (Finset ι)) (x : Cube ι) : ℝ :=
  ∑ s ∈ U, fourierCoeff h s * character s x

theorem integral_projection {ι : Type*} [Fintype ι] (h : Cube ι → ℝ)
    (hb : IsBoolean h) (U : Finset (Finset ι))
    (hi : ∀ x, ∃ z : ℤ, part h U x = (z : ℝ)) :
    ∀ x, part h U x = 0 ∨ part h U x = h x := by
  classical
  let p := part h U
  have pair (g : Cube ι → ℝ) : average (fun x => p x * g x) =
      ∑ s ∈ U, fourierCoeff h s * fourierCoeff g s := by
    calc
      _ = average (fun x => ∑ s ∈ U, fourierCoeff h s * (g x * character s x)) := by
        apply congrArg average
        funext x
        dsimp only [p, part]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [cut_avg_sum U (fun s x => fourierCoeff h s * (g x * character s x))]
        exact Finset.sum_congr rfl fun s _ => by
          rw [cut_avg_scale, coeffAvg (inferInstance : Fintype (Cube ι)) g s]
  have proj (s : Finset ι) (hs : s ∈ U) : fourierCoeff p s = fourierCoeff h s := by
    change fourierCoeff (fun x => ∑ t ∈ U, fourierCoeff h t * character t x) s = _
    rw [pack_coeff_sum U (fun t x => fourierCoeff h t * character t x)]
    simp [pack_coeff_scale, pack_coeff_ch, mul_ite, hs]
  let D (x : Cube ι) := p x * p x - p x * h x
  have E : average D = 0 := by
    have e : average D = average (fun x => p x * p x) - average (fun x => p x * h x) := by
      simp only [D, average, Finset.sum_sub_distrib, mul_sub]
    rw [e, pair p, pair h]
    exact sub_eq_zero.mpr (Finset.sum_congr rfl fun s hs => by rw [proj s hs])
  have NN (z : ℤ) : (0 : ℝ) ≤ (z : ℝ) * ((z : ℝ) - 1) := by
    have hn : 0 ≤ z * (z-1) := by
      by_cases hz : z ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
      · exact mul_nonneg (by omega) (by omega)
    exact_mod_cast hn
  have nn (x : Cube ι) : 0 ≤ D x := by
    obtain ⟨z,hz⟩ := hi x
    change p x = (z : ℝ) at hz
    dsimp only [D]
    rcases hb x with e | e
    · rw [hz,e]
      have hn := NN (-z)
      push_cast at hn
      nlinarith only [hn]
    · rw [hz,e]
      nlinarith only [NN z]
  unfold average at E
  have Z : ∑ x, D x = 0 := (mul_eq_zero.mp E).resolve_left (by positivity)
  intro x
  have Zx : D x = 0 := le_antisymm
    ((Finset.single_le_sum (f := D) (fun y _ => nn y) (Finset.mem_univ x)).trans Z.le) (nn x)
  have prod0 : p x * (p x - h x) = 0 := by rw [mul_sub]; exact Zx
  exact (mul_eq_zero.mp prod0).imp_right sub_eq_zero.mp

private theorem kernel {n : ℕ} (y x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), character s y * character s x) =
      if y = x then (Fintype.card (Cube (Fin n)) : ℝ) else 0 := by
  classical
  have h : (∑ s : Finset (Fin n), character s y * character s x) =
      ∏ i, (1 + sign (y i) * sign (x i)) := by
    calc
      _ = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
          ∏ i ∈ s, (sign (y i) * sign (x i)) := by
            simp [character, Finset.prod_mul_distrib]
      _ = _ := (Finset.prod_one_add _).symm
  rw [h]
  by_cases eq : y = x
  · subst y
    norm_num [pack_sign_sq, Cube]
  · rw [if_neg eq]
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by
      by_contra! hh
      exact eq (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by
      cases a : y i <;> cases b : x i <;> simp_all [sign])

private theorem inversion {n : ℕ} (h : Cube (Fin n) → ℝ) (x : Cube (Fin n)) :
    (∑ s : Finset (Fin n), fourierCoeff h s * character s x) = h x := by
  classical
  let c : ℝ := Fintype.card (Cube (Fin n))
  have hc : c ≠ 0 := by dsimp [c]; positivity
  calc
    _ = c⁻¹ * ∑ s : Finset (Fin n), ∑ y, h y * (character s y * character s x) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [coeffAvg (inferInstance : Fintype (Cube (Fin n))) h s]
      unfold average
      dsimp only [c]
      rw [mul_assoc, Finset.sum_mul]
      simp only [mul_assoc]
    _ = c⁻¹ * ∑ y, h y * (∑ s : Finset (Fin n), character s y * character s x) := by
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (h x * c) := by simp [kernel, c, mul_ite]
    _ = h x := by field_simp [hc]

private def incl (n : ℕ) : Fin n ↪ Fin (n+2) :=
  (Fin.succEmb n).trans (Fin.succEmb (n+1))

private def anchor {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+2)) :=
  packLift 0 (s.map (incl n))

private theorem fresh {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n+2)) ∉ s.map (incl n) := by
  intro hi
  obtain ⟨i,_,he⟩ := Finset.mem_map.mp hi
  exact Fin.succ_ne_zero i.succ he

private theorem anchor_card {n : ℕ} (s : Finset (Fin n)) :
    (anchor s).card = if Even s.card then s.card+1 else s.card := by
  by_cases he : Even s.card <;>
    simp [anchor, packLift, he, Finset.card_insert_of_notMem (fresh s)]

private def addr {n : ℕ} (x : Cube (Fin (n+2))) (i : Fin n) : Bool :=
  if x 0 then !(x (incl n i)) else x (incl n i)

private theorem addr_sign {n : ℕ} (x : Cube (Fin (n+2))) (i : Fin n) :
    sign (addr x i) = sign (x 0) * sign (x (incl n i)) := by
  cases a : x 0 <;> cases b : x (incl n i) <;> norm_num [addr, sign, a, b]

private theorem anchor_char {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin (n+2))) :
    character (anchor s) x = sign (x 0) * character s (addr x) := by
  unfold anchor
  rw [← pack_lift_char 0 _ (fresh s)]
  simp [character, addr_sign, Finset.prod_mul_distrib]

private theorem compl_char {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    character sᶜ x = character Finset.univ x * character s x := by
  have hd : Disjoint sᶜ s := Finset.disjoint_left.mpr (by simp)
  have hu : sᶜ ∪ s = Finset.univ := by
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  have e : character Finset.univ x = character sᶜ x * character s x := by
    unfold character
    rw [← Finset.prod_union hd, hu]
  rw [e, mul_assoc, cut_char_self, mul_one]

private def mask {n : ℕ} (k : ℕ) (s : Finset (Fin n)) : Finset (Fin (n+2)) :=
  if s.card ≤ k then anchor s else (anchor s)ᶜ

private theorem mask_card {k : ℕ} (hk : Odd k) (s : Finset (Fin (2*k))) :
    (mask k s).card ≤ k ∧
      ((mask k s).card = 1 ↔ s.card ≤ 1 ∨ s.card = 2*k) := by
  obtain ⟨j,hj⟩ := hk
  have hn := Finset.card_le_univ s
  rw [Fintype.card_fin] at hn
  by_cases hs : s.card ≤ k
  · rw [mask, if_pos hs, anchor_card]
    by_cases he : Even s.card
    · rw [if_pos he]
      obtain ⟨b,hb⟩ := he
      omega
    · rw [if_neg he]
      obtain ⟨b,hb⟩ := (Nat.even_or_odd s.card).resolve_left he
      omega
  · rw [mask, if_neg hs, Finset.card_compl, Fintype.card_fin, anchor_card]
    by_cases he : Even s.card
    · rw [if_pos he]
      obtain ⟨b,hb⟩ := he
      omega
    · rw [if_neg he]
      obtain ⟨b,hb⟩ := (Nat.even_or_odd s.card).resolve_left he
      omega

private theorem ones {n : ℕ} (s : Finset (Fin n)) :
    (∑ i, if s = {i} then (1:ℝ) else 0) = if s.card = 1 then 1 else 0 := by
  by_cases hs : s.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
    simp
  · have h (i : Fin n) : s ≠ {i} := by rintro rfl; simp at hs
    simp [hs,h]

private theorem levels {n : ℕ} (hn : 1 < n) (a : Finset (Fin n) → ℝ) :
    (∑ s, if s.card ≤ 1 ∨ s.card = n then a s else 0) =
      a ∅ + (∑ i, a {i}) + a Finset.univ := by
  classical
  have full (s : Finset (Fin n)) : s.card = n ↔ s = Finset.univ := by
    constructor
    · intro he
      exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [he])
    · rintro rfl
      simp
  have spl (s : Finset (Fin n)) : (if s.card ≤ 1 ∨ s.card = n then a s else 0) =
      (if s = ∅ then a s else 0) + (if s.card = 1 then a s else 0) +
      (if s = Finset.univ then a s else 0) := by
    have hz : s = ∅ ↔ s.card = 0 := Finset.card_eq_zero.symm
    simp only [hz, (full s).symm]
    split_ifs <;> first | omega | ring
  have mid : (∑ s : Finset (Fin n), if s.card = 1 then a s else 0) = ∑ i, a {i} := by
    calc
      _ = ∑ s : Finset (Fin n), ∑ i : Fin n, if s = {i} then a s else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : s.card = 1
        · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hs
          simp
        · have ne (i : Fin n) : s ≠ {i} := by rintro rfl; simp at hs
          simp [hs,ne]
      _ = _ := by rw [Finset.sum_comm]; simp
  simp_rw [spl, Finset.sum_add_distrib]
  rw [mid]
  simp

theorem complete {k : ℕ} (hk : Odd k) (h : Cube (Fin (2*k)) → ℝ) (hb : IsBoolean h)
    (hi : ∀ y, ∃ z : ℤ,
      part h (Finset.univ.filter (fun s => s.card ≤ k)) y = (z : ℝ)) :
    ∃ f : Cube (Fin (2*k+2)) → ℝ, IsBoolean f ∧ fourierDegree f ≤ k ∧
      singletonSum f = average h + singletonSum h + fourierCoeff h Finset.univ := by
  classical
  let U := Finset.univ.filter (fun s : Finset (Fin (2*k)) => s.card ≤ k)
  let a := fourierCoeff h
  let f (x : Cube (Fin (2*k+2))) := ∑ s, a s * character (mask k s) x
  have E (x : Cube (Fin (2*k+2))) :
      f x = sign (x 0) * (character Finset.univ x * h (addr x) +
        (1-character Finset.univ x) * part h U (addr x)) := by
    let v (s : Finset (Fin (2*k))) := a s * character s (addr x)
    let e := character Finset.univ x
    have pt (s : Finset (Fin (2*k))) : a s * character (mask k s) x =
        sign (x 0) * (e * v s + (1-e) * (if s.card ≤ k then v s else 0)) := by
      by_cases hs : s.card ≤ k <;> simp [mask, hs, compl_char, anchor_char, e, v] <;> ring
    have hp : (∑ s, if s.card ≤ k then v s else 0) = part h U (addr x) := by
      simp [part, U, Finset.sum_filter, v, a]
    change (∑ s, a s * character (mask k s) x) = _
    simp_rw [pt]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      show (∑ s, v s) = h (addr x) from inversion h _, hp]
  have coeff (t : Finset (Fin (2*k+2))) : fourierCoeff f t =
      ∑ s, a s * (if mask k s = t then 1 else 0) := by
    change fourierCoeff (fun x => ∑ s, a s * character (mask k s) x) t = _
    rw [pack_coeff_sum Finset.univ (fun s x => a s * character (mask k s) x)]
    simp only [pack_coeff_scale, pack_coeff_ch]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    rw [E]
    have ep : character Finset.univ x = -1 ∨ character Finset.univ x = 1 := by
      have hh := cut_char_self Finset.univ x
      have hz : (character Finset.univ x + 1) * (character Finset.univ x - 1) = 0 := by
        nlinarith only [hh]
      rcases mul_eq_zero.mp hz with he | he <;> [left; right] <;> linarith
    rcases integral_projection h hb U hi (addr x) with hp | hp <;>
      rcases hb (addr x) with hh | hh <;> rcases ep with he | he <;>
      cases hx : x 0 <;> norm_num [hp,hh,he,sign,hx]
  · apply Finset.sup_le
    intro t ht
    by_contra! hg
    have ne (s : Finset (Fin (2*k))) : mask k s ≠ t := by
      rintro rfl
      exact (not_le_of_gt hg) (mask_card hk s).1
    exact (Finset.mem_filter.mp ht).2 (by simp [coeff,ne])
  · have hn : 1 < 2*k := by obtain ⟨j,hj⟩ := hk; omega
    have empty : a ∅ = average h := by
      change fourierCoeff h ∅ = _
      rw [coeffAvg (inferInstance : Fintype (Cube (Fin (2*k)))) h ∅]
      simp [character]
    unfold singletonSum
    simp_rw [coeff]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ones, (mask_card hk _).2, mul_ite, mul_one, mul_zero]
    rw [levels hn a, empty]

theorem septic_seed_of_slice (h : Cube (Fin 14) → ℝ) (hb : IsBoolean h)
    (hi : ∀ y, ∃ z : ℤ, part h (Finset.univ.filter (fun s => s.card ≤ 7)) y = (z : ℝ))
    (hs : 85 / 32 ≤ average h + singletonSum h + fourierCoeff h Finset.univ) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      Real.sqrt (fourierDegree f) < singletonSum f := by
  obtain ⟨f,hf,hd,hL⟩ := complete (k := 7) (by decide) h hb hi
  refine ⟨f,hf,hd,?_⟩
  have hd' : (fourierDegree f : ℝ) ≤ 7 := by exact_mod_cast hd
  have hh := Real.sq_sqrt (Nat.cast_nonneg (fourierDegree f) :
    (0:ℝ) ≤ fourierDegree f)
  rw [hL]
  by_contra! hn
  have he := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 85/32) (hs.trans hn)
  nlinarith only [he,hh,hd']

namespace SepticSearch

abbrev Data := Cube (Fin 14)
abbrev Mask := Finset (Fin 14)

def isign (b : Bool) : ℤ := if b then -1 else 1

def intChar (s : Mask) (x : Data) : ℤ := ∏ i ∈ s, isign (x i)

def numerator (B : Data → Bool) (s : Mask) : ℤ := ∑ x, isign (B x) * intChar s x

def upper : Finset Mask := Finset.univ.filter (fun s => 7 < s.card)

def newtonNum (B : Data → Bool) (t : Mask) : ℤ :=
  (-2 : ℤ)^t.card * ∑ s ∈ upper, if t ⊆ sᶜ then numerator B s else 0

def score (B : Data → Bool) : ℤ :=
  numerator B ∅ + (∑ i, numerator B {i}) + numerator B Finset.univ

private noncomputable def val (B : Data → Bool) (x : Data) : ℝ := isign (B x)

private theorem castChar (s : Mask) (x : Data) : (intChar s x : ℝ) = character s x := by
  simp only [intChar, character, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases e : x i <;> norm_num [isign, sign, e]

private theorem castNum (B : Data → Bool) (s : Mask) :
    (numerator B s : ℝ) = 16384 * fourierCoeff (val B) s := by
  have hc : (Fintype.card Data : ℝ) = 16384 := by norm_num [Data, Cube]
  rw [coeffAvg (inferInstance : Fintype Data) (val B) s, average, hc]
  simp only [numerator, Int.cast_sum, Int.cast_mul, castChar, val]
  ring

private def pins (y : Data) : Mask := Finset.univ.filter (fun i => y i = true)

private noncomputable def basis (t : Mask) (y : Data) : ℝ :=
  if t ⊆ pins y then (-2 : ℝ)^t.card else 0

private theorem expandChar (s : Mask) (y : Data) :
    character s y = ∑ t : Mask, if t ⊆ s then basis t y else 0 := by
  classical
  let w (i : Fin 14) : ℝ := if i ∈ pins y then -2 else 0
  have bit (i : Fin 14) : sign (y i) = 1 + w i := by
    cases e : y i <;> norm_num [pins, w, sign, e]
  have prod (t : Mask) : ∏ i ∈ t, w i = basis t y := by
    by_cases ht : t ⊆ pins y
    · rw [basis, if_pos ht]
      calc
        _ = ∏ _i ∈ t, (-2 : ℝ) := Finset.prod_congr rfl fun i hi => if_pos (ht hi)
        _ = _ := by simp
    · rw [basis, if_neg ht]
      have bad : ∃ i, i ∈ t ∧ i ∉ pins y := by
        by_contra! good
        exact ht (fun i hi => good i hi)
      obtain ⟨i,hi,hb⟩ := bad
      exact Finset.prod_eq_zero hi (if_neg hb)
  have filt : Finset.univ.filter (fun t : Mask => t ⊆ s) = s.powerset := by
    ext t
    simp
  calc
    _ = ∏ i ∈ s, (1 + w i) := Finset.prod_congr rfl fun i _ => bit i
    _ = ∑ t ∈ s.powerset, ∏ i ∈ t, w i := Finset.prod_one_add s
    _ = _ := by
      rw [← Finset.sum_filter, filt]
      exact Finset.sum_congr rfl fun t _ => prod t

private theorem tail_integer (B : Data → Bool)
    (hd : ∀ t : Mask, t.card ≤ 6 → (16384 : ℤ) ∣ newtonNum B t) (y : Data) :
    ∃ z : ℤ, (∑ s ∈ upper, fourierCoeff (val B) s * character sᶜ y) = (z : ℝ) := by
  classical
  have W (t : Mask) : ∃ c : ℤ, newtonNum B t = 16384 * c := by
    by_cases ht : t.card ≤ 6
    · exact hd t ht
    · have ne (s : Mask) (hs : s ∈ upper) : ¬t ⊆ sᶜ := by
        intro h
        have h₁ := Finset.card_le_card h
        rw [Finset.card_compl, Fintype.card_fin] at h₁
        have h₂ : 7 < s.card := (Finset.mem_filter.mp hs).2
        omega
      have zero : (∑ s ∈ upper, if t ⊆ sᶜ then numerator B s else 0) = 0 :=
        Finset.sum_eq_zero fun s hs => if_neg (ne s hs)
      exact ⟨0, by simp [newtonNum,zero]⟩
  choose c hc using W
  have coeff (t : Mask) : (-2 : ℝ)^t.card *
      (∑ s ∈ upper, if t ⊆ sᶜ then fourierCoeff (val B) s else 0) = (c t : ℝ) := by
    have e : (newtonNum B t : ℝ) = 16384 * (c t : ℝ) := by exact_mod_cast hc t
    have cs (s : Mask) : ((if t ⊆ sᶜ then numerator B s else 0 : ℤ) : ℝ) =
        16384 * (if t ⊆ sᶜ then fourierCoeff (val B) s else 0) := by
      by_cases h : t ⊆ sᶜ <;> simp [h,castNum]
    have ep : (((-2 : ℤ)^t.card : ℤ) : ℝ) = (-2 : ℝ)^t.card := by norm_cast
    rw [newtonNum, Int.cast_mul, ep, Int.cast_sum] at e
    simp_rw [cs] at e
    rw [← Finset.mul_sum] at e
    linear_combination e / 16384
  refine ⟨∑ t ∈ (pins y).powerset, c t, ?_⟩
  calc
    _ = ∑ s ∈ upper, ∑ t : Mask,
        fourierCoeff (val B) s * (if t ⊆ sᶜ then basis t y else 0) := by
          simp only [expandChar, Finset.mul_sum]
    _ = ∑ t : Mask, ∑ s ∈ upper,
        fourierCoeff (val B) s * (if t ⊆ sᶜ then basis t y else 0) := Finset.sum_comm
    _ = ∑ t : Mask, if t ⊆ pins y then (c t : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t ⊆ pins y
      · rw [if_pos ht, ← coeff t, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : t ⊆ sᶜ <;> simp [hs,basis,ht,mul_comm]
      · simp [basis,ht]
    _ = _ := by
      have hf : Finset.univ.filter (fun t : Mask => t ⊆ pins y) = (pins y).powerset := by
        ext t
        simp
      rw [← Finset.sum_filter, hf, Int.cast_sum]

/-- A binary slice suffices. All the constraints on its signed entries are
linear integer congruences, indexed only by subsets of size at most six,
and one linear score inequality. -/
theorem seed_of_integer_tests (B : Data → Bool)
    (hd : ∀ t : Mask, t.card ≤ 6 → (16384 : ℤ) ∣ newtonNum B t)
    (hs : 43520 ≤ score B) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      Real.sqrt (fourierDegree f) < singletonSum f := by
  classical
  have hb : IsBoolean (val B) := by
    intro x
    cases e : B x <;> norm_num [val,isign,e]
  apply septic_seed_of_slice (val B) hb
  · intro y
    obtain ⟨z,hz⟩ := tail_integer B hd y
    have e : part (val B) (Finset.univ.filter (fun s => s.card ≤ 7)) y +
        character Finset.univ y * (∑ s ∈ upper, fourierCoeff (val B) s * character sᶜ y) =
        val B y := by
      have pt (s : Mask) : character Finset.univ y *
          (fourierCoeff (val B) s * character sᶜ y) = fourierCoeff (val B) s * character s y := by
        calc
          _ = (character Finset.univ y * character Finset.univ y) *
              (fourierCoeff (val B) s * character s y) := by rw [compl_char]; ring
          _ = _ := by rw [cut_char_self,one_mul]
      calc
        _ = ∑ s : Mask, fourierCoeff (val B) s * character s y := by
          rw [Finset.mul_sum]
          simp_rw [pt]
          simp only [part, upper, Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : s.card ≤ 7
          · simp [h,not_lt.mpr h]
          · simp [h,lt_of_not_ge h]
        _ = _ := inversion _ _
    rw [hz] at e
    refine ⟨isign (B y) - intChar Finset.univ y * z, ?_⟩
    simp only [Int.cast_sub,Int.cast_mul,castChar]
    change _ = val B y - character Finset.univ y * (z : ℝ)
    linarith only [e]
  · have e : (43520 : ℝ) ≤ (score B : ℝ) := by exact_mod_cast hs
    have empty : fourierCoeff (val B) ∅ = average (val B) := by
      rw [coeffAvg (inferInstance : Fintype Data)]
      simp [character]
    simp only [score, Int.cast_add, Int.cast_sum, castNum, empty, ← Finset.mul_sum] at e
    unfold singletonSum
    linarith only [e]

end SepticSearch
end ParityCompletion
```
