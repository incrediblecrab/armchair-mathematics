import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


-- from e01/library/l00
theorem fork_gram_certificate (a b c u v w : ℝ)
    (ha : 32 ≤ a) (ha' : a ≤ (101 / 100 : ℝ)^2 * 32)
    (hb : 32 ≤ b) (hb' : b ≤ (101 / 100 : ℝ)^2 * 32)
    (hc : 9 ≤ c) (hc' : c ≤ (101 / 100 : ℝ)^2 * 9)
    (hu : 64 ≤ a + b - 2*u) (hu' : a + b - 2*u ≤ (101 / 100 : ℝ)^2 * 64)
    (hv : 9 ≤ a + c - 2*v) (hv' : a + c - 2*v ≤ (101 / 100 : ℝ)^2 * 9)
    (hw : 41 ≤ b + c - 2*w) (hw' : b + c - 2*w ≤ (101 / 100 : ℝ)^2 * 41) :
    |u| < 1 ∧ |w| < 1 ∧ |v| < 33/2 ∧
      623/4 ≤ a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 := by
  have U : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have V : |v| < 33/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have W : |w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨U, W, V, ?_⟩
  have term {x q s t : ℝ} (hx : x ≤ s) (hs : 0 ≤ s) (hq : |q| ≤ t) :
      x*q^2 ≤ s*t^2 := by
    apply mul_le_mul hx _ (sq_nonneg q) hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq 2
  have A := term (show a ≤ 33 by linarith) (by norm_num) W.le
  have B := term (show b ≤ 33 by linarith) (by norm_num) V.le
  have C := term (show c ≤ 10 by linarith) (by norm_num) U.le
  have M : |u*v*w| ≤ 1*(33/2)*1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul U.le V.le (abs_nonneg v) (by norm_num))
      W.le (abs_nonneg w) (by norm_num)
  have L : (32:ℝ)*32*9 ≤ a*b*c :=
    mul_le_mul (mul_le_mul ha hb (by norm_num) (by linarith)) hc
      (by norm_num) (mul_nonneg (by linarith) (by linarith))
  nlinarith only [A, B, C, M, L, neg_abs_le (u*v*w)]

-- from e01/library/l01
def forkAmp (q : Fin 4) (h s : ℝ) : ℝ :=
  if q.val = 1 then s else if q.val = 2 then h - s else 0

theorem fork_margin_contract (q : Fin 4) (h s : ℝ) (hs : 0 ≤ s) (ht : s ≤ h) :
    2 * forkAmp q h s + min s (h - s) ≤
      min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
  have aux (m : ℝ) (L : m ≤ s) (R : m ≤ h - s) :
      2 * forkAmp q h s + m ≤
        min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
    apply le_min <;> fin_cases q <;> norm_num [forkAmp] <;> linarith only [L, R, hs, ht]
  exact aux _ (min_le_left ..) (min_le_right ..)

theorem fork_separate_signs (q : Fin 4) (h s t : ℝ)
    (hq : q.val = 1 ∨ q.val = 2) :
    min s (h-s) + min t (h-t) ≤ forkAmp q h s + forkAmp q h t := by
  rcases hq with hi | hi
  · simpa [forkAmp, hi] using add_le_add (min_le_left s (h-s)) (min_le_left t (h-t))
  · simpa [forkAmp, hi] using add_le_add (min_le_right s (h-s)) (min_le_right t (h-t))

-- from e01/library/l02
theorem fork_tail_telescope (A m : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, 2 * A i + m (i+1) ≤ m i) :
    2 * (∑ i ∈ Finset.range n, A i) + m n ≤ m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have last := step n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

-- from e01/library/l03
theorem fork_separate_quarters (i j : Fin 4) (h s t : ℝ) (hh : 0 ≤ h)
    (hij : i.val < j.val) :
    min s (h-s) + min t (h-t) ≤
      ((j.val : ℝ)*h+t) - ((i.val : ℝ)*h+s) := by
  have hidx : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have gap := mul_le_mul_of_nonneg_right hidx hh
  linarith [min_le_right s (h-s), min_le_left t (h-t)]

-- from e01/library/l04
theorem fork_fold_pythagoras (u v r t z : ℝ) (hu : u^2 + v^2 = 1) :
    (r*t*u-z*v)^2 + (r*t*v+z*u)^2 = (r*t)^2+z^2 := by
  linear_combination ((r*t)^2+z^2) * hu

-- from e01/library/l05
theorem fork_perturb_half {X : Type*} [PseudoMetricSpace X] (x y p q : X)
    (ht : dist x p + dist y q ≤ dist p q / 2) :
    dist p q / 2 ≤ dist x y ∧ dist x y ≤ 3 * dist p q / 2 := by
  have a := dist_triangle p x q
  have b := dist_triangle x y q
  have c := dist_triangle x p y
  have d := dist_triangle p q y
  rw [dist_comm p x] at a
  rw [dist_comm q y] at d
  constructor <;> linarith

theorem fork_fold_comparison {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x₁ x₂ p₁ p₂ : X) (y₁ y₂ q₁ q₂ : Y)
    (heq : dist p₁ p₂ = dist q₁ q₂)
    (hx : dist x₁ p₁ + dist x₂ p₂ ≤ dist p₁ p₂ / 2)
    (hy : dist y₁ q₁ + dist y₂ q₂ ≤ dist q₁ q₂ / 2) :
    dist x₁ x₂ / 3 ≤ dist y₁ y₂ ∧ dist y₁ y₂ ≤ 3 * dist x₁ x₂ := by
  obtain ⟨L, U⟩ := fork_perturb_half _ _ _ _ hx
  obtain ⟨L', U'⟩ := fork_perturb_half _ _ _ _ hy
  constructor <;> linarith

theorem reuse_local_labels {X : Type*} [PseudoMetricSpace X]
    (s : X → ℝ) (v : X → X → ℝ)
    (vs : ∀ x y, v x y = v y x)
    (vu : ∀ x y z, v x z ≤ max (v x y) (v y z))
    (vl : ∀ x y, v x y ≤ dist x y)
    (du : ∀ x y, dist x y ≤ |s x - s y| + v x y)
    (r : ℝ) (hr : 0 < r) (B : ℕ)
    (pack : ∀ (x : X) (W : Finset X), (∀ y ∈ W, dist y x < 8*r) →
      (∀ y ∈ W, ∀ z ∈ W, y ≠ z → r ≤ dist y z) → W.card ≤ B)
    (F : Finset X) :
    ∃ f : X → ℕ, (∀ x ∈ F, f x < B) ∧
      ∀ x ∈ F, ∀ y ∈ F, |s x - s y| ≤ 2*r → v x y < 4*r →
        (f x = f y ↔ v x y < r) := by
  classical
  induction F using Finset.strongInductionOn
  rename_i F ih
  by_cases hF : F.Nonempty
  · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image F s hF
    obtain ⟨f, hf, he⟩ := ih (F.erase i) (Finset.erase_ssubset hi)
    let A := (F.erase i).filter (fun j => s i - s j ≤ 2*r ∧ v i j < 4*r)
    have memA {j : X} (hj : j ∈ A) :
        j ∈ F.erase i ∧ s i - s j ≤ 2*r ∧ v i j < 4*r :=
      Finset.mem_filter.mp hj
    have equivA {j k : X} (hj : j ∈ A) (hk : k ∈ A) :
        f j = f k ↔ v j k < r := by
      obtain ⟨hj', hjh, hjv⟩ := memA hj
      obtain ⟨hk', hkh, hkv⟩ := memA hk
      apply he j hj' k hk'
      · have jle := hmax j (Finset.mem_of_mem_erase hj')
        have kle := hmax k (Finset.mem_of_mem_erase hk')
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · apply lt_of_le_of_lt (vu j i k)
        rw [vs j i]
        exact max_lt hjv hkv
    have chooseLabel : ∃ n : ℕ, n < B ∧
        ∀ j ∈ A, (n = f j ↔ v i j < r) := by
      by_cases same : ∃ t ∈ A, v i t < r
      · obtain ⟨t, ht, hvt⟩ := same
        refine ⟨f t, hf t (memA ht).1, fun j hj => (equivA ht hj).trans ?_⟩
        constructor
        · intro h
          exact lt_of_le_of_lt (vu i t j) (max_lt hvt h)
        · intro h
          apply lt_of_le_of_lt (vu t i j)
          rw [vs t i]
          exact max_lt hvt h
      · let Pals := A.image f
        have inv (c : ℕ) (hc : c ∈ Pals) : ∃ j ∈ A, f j = c :=
          Finset.mem_image.mp hc
        let g (c : ℕ) := if h : c ∈ Pals then (inv c h).choose else i
        have spec (c : ℕ) (hc : c ∈ Pals) : g c ∈ A ∧ f (g c) = c := by
          simpa [g, hc] using (inv c hc).choose_spec
        let W := Pals.image g
        have Wsub {j : X} (hj : j ∈ W) : j ∈ A := by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
          exact (spec c hc).1
        have iW : i ∉ W := fun hiW => (Finset.mem_erase.mp (memA (Wsub hiW)).1).1 rfl
        have sizeW : W.card = Pals.card := by
          apply Finset.card_image_of_injOn
          intro c hc d hd h
          exact (spec c hc).2.symm.trans ((congrArg f h).trans (spec d hd).2)
        have apart {j : X} (hj : j ∈ W) : r ≤ dist i j := by
          have h : ¬v i j < r := fun hv => same ⟨j, Wsub hj, hv⟩
          exact (le_of_not_gt h).trans (vl i j)
        have diff {j k : X} (hj : j ∈ W) (hk : k ∈ W) (hne : j ≠ k) :
            r ≤ dist j k := by
          apply le_trans _ (vl j k)
          apply le_of_not_gt
          intro hv
          have eq := (equivA (Wsub hj) (Wsub hk)).2 hv
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hj
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
          have cd := (spec c hc).2.symm.trans (eq.trans (spec d hd).2)
          exact hne (congrArg g cd)
        have size := pack i (insert i W) (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · simpa using (show 0 < 8*r by positivity)
          · obtain ⟨hj', hs, hv⟩ := memA (Wsub hj)
            have hm := hmax j (Finset.mem_of_mem_erase hj')
            have h := du j i
            rw [abs_of_nonpos (sub_nonpos.mpr hm), vs j i] at h
            linarith) (by
          intro j hj k hk hne
          rcases Finset.mem_insert.mp hj with rfl | hj
          · rcases Finset.mem_insert.mp hk with rfl | hk
            · exact (hne rfl).elim
            · exact apart hk
          · rcases Finset.mem_insert.mp hk with rfl | hk
            · rw [dist_comm]; exact apart hj
            · exact diff hj hk hne)
        rw [Finset.card_insert_of_notMem iW, sizeW] at size
        have free : ∃ n ∈ Finset.range B, n ∉ Pals := by
          by_contra hn
          have sub : Finset.range B ⊆ Pals := by
            intro n hnB
            by_contra hnp
            exact hn ⟨n, hnB, hnp⟩
          have h := Finset.card_le_card sub
          rw [Finset.card_range] at h
          omega
        obtain ⟨n, hn, hnp⟩ := free
        refine ⟨n, Finset.mem_range.mp hn, fun j hj => ⟨?_, ?_⟩⟩
        · intro eq
          exact (hnp (Finset.mem_image.mpr ⟨j, hj, eq.symm⟩)).elim
        · intro hv
          exact (same ⟨j, hj, hv⟩).elim
    obtain ⟨n, hn, hmatch⟩ := chooseLabel
    have active {j : X} (hj : j ∈ F) (hne : j ≠ i)
        (hh : |s i - s j| ≤ 2*r) (hv : v i j < 4*r) : j ∈ A :=
      Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hj⟩,
        (le_abs_self _).trans hh, hv⟩
    refine ⟨fun j => if j = i then n else f j, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · simpa [h] using hn
      · simpa [h] using hf j (Finset.mem_erase.mpr ⟨h, hj⟩)
    · intro j hj k hk hh hv
      by_cases h : j = i
      · subst j
        by_cases h' : k = i
        · subst k
          have hv0 := vl i i
          simp only [dist_self] at hv0
          simp [show v i i < r by linarith]
        · simpa [h'] using hmatch k (active hk h' hh hv)
      · by_cases h' : k = i
        · subst k
          rw [abs_sub_comm] at hh
          rw [vs j i] at hv ⊢
          simpa [h, eq_comm] using hmatch j (active hj h hh hv)
        · simpa [h, h'] using he j (Finset.mem_erase.mpr ⟨h, hj⟩)
            k (Finset.mem_erase.mpr ⟨h', hk⟩) hh hv
  · have h : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    subst F
    exact ⟨fun _ => 0, by simp, by simp⟩



end Problem
