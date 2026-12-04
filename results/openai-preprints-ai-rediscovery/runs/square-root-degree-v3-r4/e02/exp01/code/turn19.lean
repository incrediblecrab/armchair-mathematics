import Mathlib

open scoped BigOperators

namespace Problem

abbrev Cube (ι : Type*) := ι → Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def average {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def character {ι : Type*} (s : Finset ι) (x : Cube ι) : ℝ :=
  ∏ i ∈ s, sign (x i)

noncomputable def fourierCoeff {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) : ℝ := by
  classical
  exact average (fun x => f x * character s x)

noncomputable def fourierDegree {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset ι => fourierCoeff f s ≠ 0)).sup Finset.card

def IsBoolean {α : Type*} (f : α → ℝ) : Prop :=
  ∀ x, f x = -1 ∨ f x = 1

noncomputable def singletonSum {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) : ℝ :=
  ∑ i, fourierCoeff f {i}

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ C * Real.sqrt (fourierDegree f)


-- from e01/library/l00
private def weight7 (x : Cube (Fin 7)) : ℕ :=
  (Finset.univ.filter fun i => x i = true).card

private def dualCoeff7 (s : Finset (Fin 7)) : ℤ :=
  if s.card ≤ 3 then 0 else if s.card ≤ 5 then 1 else 3

private def intChar7 (s : Finset (Fin 7)) (x : Cube (Fin 7)) : ℤ :=
  ∏ i ∈ s, if x i then (-1 : ℤ) else 1

private def separator7 (x : Cube (Fin 7)) : ℤ :=
  ∑ s : Finset (Fin 7), dualCoeff7 s * intChar7 s x

private def margin7 (x : Cube (Fin 7)) : ℤ :=
  if weight7 x = 0 then separator7 x else
    if weight7 x = 1 then -separator7 x else -|separator7 x|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem margin7_sum : ∑ x : Cube (Fin 7), margin7 x = 48 := by
  decide +kernel

private theorem intChar7_cast (s : Finset (Fin 7)) (x : Cube (Fin 7)) :
    (intChar7 s x : ℝ) = character s x := by
  simp only [intChar7, character, Int.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases h : x i <;> simp [sign]

private theorem raw_zero_of_average {α : Type*} [Nonempty α] {j : Fintype α}
    {g : α → ℝ} (h : @average α j g = 0) (i : Fintype α) :
    (@Finset.univ α i).sum g = 0 := by
  have he : i = j := Subsingleton.elim _ _
  subst i
  letI : Fintype α := j
  unfold average at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

private theorem raw_vanish_above_degree {ι : Type*} [Fintype ι]
    (j : Fintype (Cube ι)) (f : Cube ι → ℝ) (s : Finset ι)
    (hs : fourierDegree f < s.card) :
    (@Finset.univ (Cube ι) j).sum (fun x => f x * character s x) = 0 := by
  classical
  have hz : fourierCoeff f s = 0 := by
    by_contra hn
    have hm : s ∈ (Finset.univ.filter fun t : Finset ι => fourierCoeff f t ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    have hl : s.card ≤ fourierDegree f := Finset.le_sup (f := Finset.card) hm
    exact (Nat.not_le_of_lt hs) hl
  unfold fourierCoeff at hz
  exact raw_zero_of_average hz j

set_option maxHeartbeats 1500000 in
theorem seven_sensitive_not_cubic (f : Cube (Fin 7) → ℝ) (hf : IsBoolean f)
    (h0 : ∀ x, weight7 x = 0 → f x = 1)
    (h1 : ∀ x, weight7 x = 1 → f x = -1) :
    ¬ fourierDegree f ≤ 3 := by
  intro hd
  have vanish (s : Finset (Fin 7)) (hs : 3 < s.card) :
      ∑ x, f x * character s x = 0 :=
    raw_vanish_above_degree inferInstance f s (lt_of_le_of_lt hd hs)
  have expand (x : Cube (Fin 7)) :
      (separator7 x : ℝ) = ∑ s, (dualCoeff7 s : ℝ) * character s x := by
    simp only [separator7, Int.cast_sum, Int.cast_mul, intChar7_cast]
  have orth : ∑ x, f x * (separator7 x : ℝ) = 0 := by
    calc
      _ = ∑ s : Finset (Fin 7), (dualCoeff7 s : ℝ) * ∑ x, f x * character s x := by
        simp_rw [expand, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro s _
        by_cases hs : s.card ≤ 3
        · simp [dualCoeff7, hs]
        · simp [vanish s (Nat.lt_of_not_ge hs)]
  have lower (x : Cube (Fin 7)) : (margin7 x : ℝ) ≤ f x * (separator7 x : ℝ) := by
    by_cases h : weight7 x = 0
    · simp [margin7, h, h0 x h]
    by_cases k : weight7 x = 1
    · simp [margin7, h, k, h1 x k]
    simp only [margin7, h, k, if_false, Int.cast_neg, Int.cast_abs]
    rcases hf x with hx | hx
    · rw [hx, neg_one_mul]
      exact neg_le_neg (le_abs_self _)
    · rw [hx, one_mul]
      exact neg_abs_le _
  have bad := Finset.sum_le_sum (s := Finset.univ) (fun x _ => lower x)
  rw [← Int.cast_sum, margin7_sum, orth] at bad
  norm_num at bad

-- from e01/library/l01
theorem restriction_shell_elim (p q r t b₀ b₁ b₂ b₃ e₀ e₂ e₄ : ℝ)
    (h₀ : p - b₀ = e₀ + e₂ + e₄)
    (h₁ : q + p - b₁ = 11 * e₀ + 7 * e₂ + 3 * e₄)
    (h₂ : r + q - b₂ = 55 * e₀ + 19 * e₂ - e₄)
    (h₃ : t + r - b₃ = 165 * e₀ + 21 * e₂ - 11 * e₄) :
    -50 * p + 20 * q - 6 * r + t = -77 * b₀ + 27 * b₁ - 7 * b₂ + b₃ := by
  linear_combination -77 * h₀ + 27 * h₁ - 7 * h₂ + h₃

-- from e01/library/l02
def profile13Inc (A : Finset (Finset (Fin 13))) (i : Fin 13) : ℕ :=
  ∑ s ∈ A, if i ∈ s then 1 else 0

theorem profile13Inc_sum (A : Finset (Finset (Fin 13))) (k : ℕ)
    (hk : ∀ s ∈ A, s.card = k) :
    ∑ i, profile13Inc A i = A.card * k := by
  classical
  unfold profile13Inc
  rw [Finset.sum_comm]
  calc
    _ = ∑ _s ∈ A, k := by
      apply Finset.sum_congr rfl
      intro s hs
      simpa [Finset.sum_boole] using hk s hs
    _ = _ := by simp

theorem profile13Inc_bounds (A : Finset (Finset (Fin 13))) (i : Fin 13) :
    profile13Inc A i ≤ A.card ∧
      ((∀ s ∈ A, s.card = 1) → profile13Inc A i ≤ 1) := by
  classical
  have he : profile13Inc A i = (A.filter (fun s => i ∈ s)).card := by
    simp [profile13Inc, Finset.sum_boole]
  rw [he]
  refine ⟨Finset.card_le_card (Finset.filter_subset _ _), ?_⟩
  intro hk
  have hsub : A.filter (fun s => i ∈ s) ⊆ ({{i}} : Finset (Finset (Fin 13))) := by
    intro s hs
    obtain ⟨hsA, hi⟩ := Finset.mem_filter.mp hs
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (hk s hsA)
    have hij : i = j := by simpa using hi
    simp [hij]
  simpa using Finset.card_le_card hsub

-- from e01/library/l03
theorem profile13_walsh_obstruction (a b c d : Fin 13 → ℕ)
    (ha : ∀ i, a i ≤ 1) (hd : ∀ i, d i ≤ 10)
    (hA : ∑ i, a i = 3) (hB : ∑ i, b i = 24) (hD : ∑ i, d i = 40) :
    ¬ ∀ i, ∃ u v w : ℝ,
      (a i : ℝ) = u + v + w ∧
      (b i : ℝ) + a i - 3 = 12*u + 8*v + 4*w ∧
      (c i : ℝ) + b i - 12 = 66*u + 26*v + 2*w ∧
      (d i : ℝ) + c i - 10 = 220*u + 40*v - 12*w := by
  intro hfit
  have hpoint (i : Fin 13) : 12 + 12 * a i ≤ d i + 6 * b i := by
    obtain ⟨u,v,w,h0,h1,h2,h3⟩ := hfit i
    have hr : (d i : ℝ) + 27 * b i = 19 + 7 * c i + 77 * a i := by
      linarith only [h0,h1,h2,h3]
    have hn : d i + 27 * b i = 19 + 7 * c i + 77 * a i := by
      exact_mod_cast hr
    have hda := hd i
    have haa := ha i
    by_cases h : a i = 0
    · by_cases hb : 2 ≤ b i
      · omega
      · have hb' : b i = 1 := by omega
        have hc : 2 ≤ c i := by omega
        omega
    · have hb : 4 ≤ b i := by omega
      omega
  have hsum : ∑ i, (12 + 12 * a i) ≤ ∑ i, (d i + 6 * b i) :=
    Finset.sum_le_sum (fun i _ => hpoint i)
  norm_num [Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB, hD] at hsum

-- from e01/library/l04
theorem quartic_reverse_cost {a v : ℤ}
    (hmin : 8 ≤ v) (hmean : 8 * a ≤ v)
    (hgap : a = 1 → 12 ≤ v) :
    4 ≤ 3 * (a * a - a) + (v - 8 * a) := by
  by_cases h1 : a = 1
  · have hh := hgap h1
    subst a
    omega
  by_cases h0 : a ≤ 0
  · nlinarith [mul_self_nonneg a]
  · have ha : 2 ≤ a := by omega
    have hh : 0 ≤ (a - 2) * (a + 1) := mul_nonneg (by omega) (by omega)
    nlinarith

-- from e01/library/l05
set_option maxHeartbeats 2000000 in
theorem quartic_endpoint_screen
    {u v A B r s t d1 d2 d3 d4 W2 W3 : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : (u = 1 ∧ A = r) ∨ (u = -1 ∧ A = -r ∧ r ≤ t))
    (hB : (v = -1 ∧ B = s) ∨ (v = 1 ∧ B = -s ∧ s ≤ t))
    (h1 : d1 = 3 * (u - v) - A - B)
    (h2 : d2 = 4 * (u + v) - A + B)
    (h3 : d3 = A + B - u + v)
    (h4 : d4 = A - B - 2 * (u + v))
    (h2p : 2 * d2 ≤ W2) (h2n : -(2 * d2) ≤ W2)
    (h3p : 2 * d3 ≤ W3) (h3n : -(2 * d3) ≤ W3)
    (hbudget : 22 * d1 + 2 * W2 + W3 + 4 * t ≤ 256)
    (hpos : 1080 * d1 + 900 * d2 + 750 * d3 + 625 * d4 ≤ 5184)
    (hneg : -5184 ≤ -(1080 * d1) + 900 * d2 - 750 * d3 + 625 * d4) :
    d1 ≤ 8 := by
  have hw2 : 0 ≤ W2 := by omega
  have hw3 : 0 ≤ W3 := by omega
  by_contra! h
  rcases hA with ⟨hu, hA⟩ | ⟨hu, hA, hrt⟩ <;>
    rcases hB with ⟨hv, hB⟩ | ⟨hv, hB, hst⟩ <;>
    by_cases h9 : d1 ≤ 9 <;>
    by_cases heq : r = s <;>
    by_cases hlt : r < s <;> omega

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



end Problem
