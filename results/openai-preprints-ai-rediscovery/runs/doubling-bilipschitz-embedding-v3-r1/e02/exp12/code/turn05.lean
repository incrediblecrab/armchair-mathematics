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

theorem grid_iter_cover {S : Set RealL2} {b : ℕ} (h : DoublingAtMost S b)
    (x : S) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ C : Finset S, C.card ≤ b^n ∧
      ∀ y : S, dist y x < r → ∃ c ∈ C, dist y c < r / 2^n := by
  classical
  induction n with
  | zero =>
    refine ⟨{x}, by simp, ?_⟩
    intro y hy
    exact ⟨x, by simp, by simpa using hy⟩
  | succ n ih =>
    obtain ⟨C, hC, hcover⟩ := ih
    choose F hF hcov using fun c : S => h c (r / 2^n) (by positivity)
    refine ⟨C.biUnion F, ?_, ?_⟩
    · calc
        (C.biUnion F).card ≤ ∑ c ∈ C, (F c).card := by apply Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C, b := Finset.sum_le_sum fun c _ => hF c
        _ = C.card * b := by simp
        _ ≤ b^(n+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right b hC
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := hcover y hy
      obtain ⟨d, hd, hyd⟩ := hcov c y hyc
      exact ⟨d, Finset.mem_biUnion.mpr ⟨c, hc, hd⟩, by
        simpa only [pow_succ, div_div] using hyd⟩

def gridHamm {q : ℕ} (s t : Fin q → Bool) : ℕ :=
  ∑ i, if s i = t i then 0 else 1

theorem grid_match_weight {q : ℕ} (s : Fin q → Bool) :
    (∑ t : Fin q → Bool, (2:ℕ)^(q - gridHamm s t)) = 3^q := by
  classical
  let a (t : Fin q → Bool) (i : Fin q) : ℕ := if s i = t i then 1 else 0
  have he (t : Fin q → Bool) : (∑ i, a t i) + gridHamm s t = q := by
    unfold gridHamm
    rw [← Finset.sum_add_distrib]
    have hi (i : Fin q) : a t i + (if s i = t i then 0 else 1) = 1 := by
      by_cases h : s i = t i <;> simp [a, h]
    simp_rw [hi]
    simp
  calc
    _ = ∑ t : Fin q → Bool, ∏ i : Fin q, (if s i = t i then (2:ℕ) else 1) := by
      apply Finset.sum_congr rfl
      intro t _
      have ht := he t
      rw [show q - gridHamm s t = ∑ i, a t i by omega, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : s i = t i <;> simp [a, h]
    _ = ∏ i : Fin q, ∑ v : Bool, (if s i = v then (2:ℕ) else 1) := by
      rw [Fintype.prod_sum]
    _ = _ := by
      have hi (i : Fin q) : (∑ v : Bool, if s i = v then (2:ℕ) else 1) = 3 := by
        cases h : s i <;> decide +revert
      simp_rw [hi]
      simp

theorem grid_code_cover {q : ℕ} (F : Finset (Fin q → Bool))
    (hF : ∀ t, ∃ s ∈ F, 8 * gridHamm s t ≤ q) :
    4^q ≤ F.card^8 := by
  classical
  have H : 2^(q + (q-q/8)) ≤ F.card * 3^q := calc
    _ = ∑ _t : Fin q → Bool, 2^(q-q/8) := by simp [pow_add]
    _ ≤ ∑ t : Fin q → Bool, ∑ s ∈ F, 2^(q-gridHamm s t) := by
      apply Finset.sum_le_sum
      intro t _
      obtain ⟨s, hs, hd⟩ := hF t
      calc
        _ ≤ 2^(q-gridHamm s t) := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (by omega)
        _ ≤ _ := Finset.single_le_sum (f := fun u => 2^(q-gridHamm u t))
          (fun _ _ => Nat.zero_le _) hs
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [grid_match_weight, Finset.sum_const, nsmul_eq_mul]
      rfl
  have U := pow_le_pow_left₀ (Nat.zero_le _) H 8
  rw [mul_pow] at U
  have I : 4^q * (3^q)^8 ≤ (2^(q + (q-q/8)))^8 := calc
    _ = (4*3^8)^q := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm q 8]
    _ ≤ (2^15)^q := pow_le_pow_left₀ (Nat.zero_le _) (by decide) q
    _ ≤ _ := by rw [← pow_mul, ← pow_mul]; apply pow_le_pow_right₀ (by decide); omega
  exact le_of_not_gt fun h => (not_lt_of_ge (I.trans U))
    (Nat.mul_lt_mul_of_pos_right h (by positivity))

theorem grid_cube_overlap {S : Set RealL2} {b q : ℕ} (hb : DoublingAtMost S b)
    (p : (Fin q → Bool) → S) (o : S) (a : ℝ) (ha : 0 < a)
    (lower : ∀ s t, (gridHamm s t : ℝ) * a^2 ≤ dist (p s) (p t)^2)
    (upper : ∀ t, dist (p t) o ≤ 4 * (a * Real.sqrt q)) :
    4^q ≤ b^40 := by
  classical
  have hbpos : 0 < b := by
    obtain ⟨F, hF, hc⟩ := hb o 1 (by norm_num)
    obtain ⟨c, h, _⟩ := hc o (by simp)
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨c,h⟩) hF
  by_cases hq : q = 0
  · subst q
    exact pow_pos hbpos 40
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  let L := a * Real.sqrt q
  have hL : 0 < L := mul_pos ha (Real.sqrt_pos.2 hqr)
  obtain ⟨C, hC, cover⟩ := grid_iter_cover hb o (5*L) (by positivity) 5
  have pick (c : S) : ∃ s : Fin q → Bool,
      (∃ t, dist (p t) c < 5*L / 2^5) → dist (p s) c < 5*L / 2^5 := by
    by_cases h : ∃ t, dist (p t) c < 5*L / 2^5
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨fun _ => false, fun he => (h he).elim⟩
  choose rep hrep using pick
  have K := grid_code_cover (C.image rep) (by
    intro t
    obtain ⟨c, hc, ht⟩ := cover (p t) (by
      linarith only [upper t, hL, (show L = a * Real.sqrt q from rfl)])
    refine ⟨rep c, Finset.mem_image_of_mem rep hc, ?_⟩
    have hs := hrep c ⟨t, ht⟩
    have hd : dist (p (rep c)) (p t) ≤ L/3 := by
      have htri := dist_triangle (p (rep c)) c (p t)
      rw [dist_comm c (p t)] at htri
      linarith only [hs, ht, htri, hL]
    have H := pow_le_pow_left₀ dist_nonneg hd 2
    have he : (L/3)^2 = a^2 * (q:ℝ) / 9 := by
      dsimp [L]
      rw [div_pow, mul_pow, Real.sq_sqrt hqr.le]
      norm_num
    rw [he] at H
    by_contra! hn
    have hn' : (q:ℝ) < 8 * (gridHamm (rep c) t : ℝ) := by exact_mod_cast hn
    have bad := mul_lt_mul_of_pos_right hn' (sq_pos_of_pos ha)
    nlinarith only [lower (rep c) t, H, bad, mul_nonneg hqr.le (sq_nonneg a)])
  calc
    _ ≤ (C.image rep).card^8 := K
    _ ≤ (b^5)^8 := pow_le_pow_left₀ (Nat.zero_le _) (Finset.card_image_le.trans hC) 8
    _ = _ := by rw [← pow_mul]

theorem grid_interval_coloring {ι : Type*} (I : Finset ι) (lo hi : ι → ℝ) (k : ℕ)
    (proper : ∀ i ∈ I, lo i ≤ hi i)
    (depth : ∀ t : ℝ, (I.filter (fun i => lo i ≤ t ∧ t ≤ hi i)).card ≤ k) :
    ∃ c : ι → ℕ, (∀ i ∈ I, c i < k) ∧
      ∀ i ∈ I, ∀ j ∈ I, i ≠ j → c i = c j → hi i < lo j ∨ hi j < lo i := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · obtain ⟨i, hiI, hm⟩ := Finset.exists_max_image I lo hn
      let J := I.erase i
      have hsub : J ⊆ I := Finset.erase_subset _ _
      have hdep (t : ℝ) : (J.filter (fun j => lo j ≤ t ∧ t ≤ hi j)).card ≤ k := by
        apply le_trans _ (depth t)
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hj', hz⟩ := Finset.mem_filter.mp hj
        exact Finset.mem_filter.mpr ⟨hsub hj', hz⟩
      obtain ⟨c, hc, hcc⟩ := ih J (Finset.erase_ssubset hiI)
        (fun j hj => proper j (hsub hj)) hdep
      let A := J.filter (fun j => lo j ≤ lo i ∧ lo i ≤ hi j)
      have hiA : i ∉ A := by simp [A, J]
      have hAk : A.card < k := by
        have hle : insert i A ⊆ I.filter (fun j => lo j ≤ lo i ∧ lo i ≤ hi j) := by
          intro j hj
          rcases Finset.mem_insert.mp hj with he | hj'
          · subst j
            exact Finset.mem_filter.mpr ⟨hiI, le_rfl, proper i hiI⟩
          · obtain ⟨hjJ, hz⟩ := Finset.mem_filter.mp hj'
            exact Finset.mem_filter.mpr ⟨hsub hjJ, hz⟩
        calc
          A.card < (insert i A).card := by simp [hiA]
          _ ≤ (I.filter (fun j => lo j ≤ lo i ∧ lo i ≤ hi j)).card :=
            Finset.card_le_card hle
          _ ≤ k := depth (lo i)
      have hf : ∃ v ∈ Finset.range k, v ∉ A.image c := by
        by_contra! h
        have H := Finset.card_le_card (show Finset.range k ⊆ A.image c from fun v hv => h v hv)
        rw [Finset.card_range] at H
        exact (not_le_of_gt hAk) (H.trans Finset.card_image_le)
      obtain ⟨v, hv, hnot⟩ := hf
      have away (j : ι) (hj : j ∈ J) (he : v = c j) : hi j < lo i := by
        by_contra! h
        have hmem : j ∈ A := Finset.mem_filter.mpr ⟨hj, hm j (hsub hj), h⟩
        exact hnot (by simpa only [he] using Finset.mem_image_of_mem c hmem)
      refine ⟨fun j => if j = i then v else c j, ?_, ?_⟩
      · intro j hj
        change (if j = i then v else c j) < k
        split_ifs with he
        · exact Finset.mem_range.mp hv
        · exact hc j (Finset.mem_erase.mpr ⟨he,hj⟩)
      · intro x hx y hy hxy he
        by_cases hxi : x = i
        · subst x
          have hyi : y ≠ i := Ne.symm hxy
          exact Or.inr (away y (Finset.mem_erase.mpr ⟨hyi, hy⟩) (by simpa [hyi] using he))
        · by_cases hyi : y = i
          · subst y
            exact Or.inl (away x (Finset.mem_erase.mpr ⟨hxi, hx⟩) (by simpa [hxi] using he.symm))
          · exact hcc x (Finset.mem_erase.mpr ⟨hxi,hx⟩) y (Finset.mem_erase.mpr ⟨hyi,hy⟩)
              hxy (by simpa [hxi,hyi] using he)
    · exact ⟨fun _ => 0, fun i hiI => (hn ⟨i,hiI⟩).elim, fun i hiI => (hn ⟨i,hiI⟩).elim⟩

theorem grid_scale_choice {m : ℕ} (hm : 0 < m) {h t : ℝ} (hh : 0 < h)
    (hl : h ≤ t) (hu : t ≤ 4 * ((m:ℝ)*h)) :
    ∃ j : ℕ, j ≤ m ∧ t/4 ≤ (j:ℝ)*h ∧ (j:ℝ)*h ≤ t := by
  classical
  let A := (Finset.range (m+1)).filter (fun j : ℕ => (j:ℝ)*h ≤ t)
  have hone : 1 ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa using hl⟩
  let j := A.max' ⟨1, hone⟩
  have hj : j ∈ A := Finset.max'_mem _ _
  have j1 : 1 ≤ j := Finset.le_max' _ _ hone
  obtain ⟨hjm, hjt⟩ := Finset.mem_filter.mp hj
  have jm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hjm)
  refine ⟨j, jm, ?_, hjt⟩
  by_cases he : j = m
  · rw [he]
    linarith only [hu]
  · have H : t < ((j+1:ℕ):ℝ)*h := by
      by_contra! hle
      have Hmem : j+1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
      have bad : j+1 ≤ j := Finset.le_max' _ _ Hmem
      omega
    have j1' : (1:ℝ) ≤ j := by exact_mod_cast j1
    have hx := mul_le_mul_of_nonneg_right j1' hh.le
    push_cast at H
    linarith only [H, hx, hh]

theorem grid_cons_energy (x T Q M : ℝ) (hx : |x| ≤ M)
    (hs : |T| ≤ (4/3 : ℝ) * (|x|/4))
    (hq : Q ≤ (16/15 : ℝ) * (|x|/4)^2) (hu : T^2 ≤ (5/3 : ℝ)*Q) :
    |x+T| ≤ (4/3 : ℝ)*M ∧ x^2+Q ≤ (16/15 : ℝ)*M^2 ∧
    (5/12 : ℝ)*(x^2+Q) ≤ (x+T)^2 ∧ (x+T)^2 ≤ (5/3 : ℝ)*(x^2+Q) := by
  have hs' : |T| ≤ |x| / 3 := by linarith only [hs]
  have ht : |x| ≤ |x+T| + |T| := by
    calc
      |x| = |(x+T) + (-T)| := by congr 1 <;> ring
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le (x+T) (-T)
  have hgap := pow_le_pow_left₀ (by positivity : 0 ≤ (2/3 : ℝ)*|x|)
    (show (2/3 : ℝ)*|x| ≤ |x+T| by linarith only [hs', ht]) 2
  have hm := pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hcross : x*T ≤ |x|*(|x|/3) := calc
    x*T ≤ |x*T| := le_abs_self _
    _ = |x|*|T| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hs' (abs_nonneg x)
  refine ⟨(abs_add_le x T).trans (by linarith only [hs', hx]), ?_, ?_, ?_⟩
  · nlinarith only [hq, hm, sq_abs x]
  · nlinarith only [hq, hgap, sq_abs x, sq_abs (x+T)]
  · nlinarith only [hu, hcross, sq_abs x]

theorem grid_fin_energy {ι : Type*} (z : ι → ℝ) (A : Finset ι)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 4*|z i| ≤ |z j| ∨ 4*|z j| ≤ |z i|) :
    ∀ M : ℝ, 0 ≤ M → (∀ i ∈ A, |z i| ≤ M) →
      |∑ i ∈ A, z i| ≤ (4/3 : ℝ)*M ∧
      (∑ i ∈ A, (z i)^2) ≤ (16/15 : ℝ)*M^2 ∧
      (5/12 : ℝ)*(∑ i ∈ A, (z i)^2) ≤ (∑ i ∈ A, z i)^2 ∧
      (∑ i ∈ A, z i)^2 ≤ (5/3 : ℝ)*(∑ i ∈ A, (z i)^2) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro M hM hbound
    by_cases hn : A.Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A (fun j => |z j|) hn
      let B := A.erase i
      have sub : B ⊆ A := Finset.erase_subset _ _
      have tail (j : ι) (hj : j ∈ B) : |z j| ≤ |z i|/4 := by
        have hji := (Finset.mem_erase.mp hj).1
        rcases sep j (sub hj) i hi hji with H | H
        · linarith only [H]
        · linarith only [H, hmax j (sub hj)]
      obtain ⟨hs, hq, _, hu⟩ := ih B (Finset.erase_ssubset hi)
        (fun j hj k hk => sep j (sub hj) k (sub hk)) (|z i|/4) (by positivity) tail
      have splitSum (f : ι → ℝ) : (∑ j ∈ A, f j) = f i + ∑ j ∈ B, f j := by
        calc
          _ = ∑ j ∈ insert i B, f j := by rw [show insert i B = A from Finset.insert_erase hi]
          _ = _ := by rw [Finset.sum_insert (show i ∉ B by simp [B])]
      rw [splitSum z, splitSum (fun j => (z j)^2)]
      exact grid_cons_energy _ _ _ _ (hbound i hi) hs hq hu
    · have hz : A = ∅ := by simpa using hn
      subst A
      simp only [Finset.sum_empty, abs_zero]
      exact ⟨by positivity, by positivity, by norm_num, by norm_num⟩

theorem grid_compress {S : Set RealL2} {n k : ℕ}
    (z : S → Fin n → ℝ) (lo hi : Fin n → ℝ)
    (metric : ∀ x y, dist x y ^ 2 = ∑ i, (z x i - z y i)^2)
    (proper : ∀ i, lo i ≤ hi i)
    (chord : ∀ x y i, z x i = z y i ∨
      lo i ≤ |z x i - z y i| ∧ 4*|z x i - z y i| ≤ hi i)
    (depth : ∀ t : ℝ, (Finset.univ.filter (fun i => lo i ≤ t ∧ t ≤ hi i)).card ≤ k) :
    ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y,
      Real.sqrt (5/12 : ℝ) * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 2 * Real.sqrt (5/12 : ℝ) * dist x y := by
  classical
  obtain ⟨c, hc, hcc⟩ := grid_interval_coloring Finset.univ lo hi k (fun i _ => proper i) depth
  let color (i : Fin n) : Fin k := ⟨c i, hc i (Finset.mem_univ _)⟩
  let A (j : Fin k) := Finset.univ.filter (fun i => color i = j)
  have regroup (u : Fin n → ℝ) : (∑ j, ∑ i ∈ A j, u i) = ∑ i, u i := by
    simp only [A, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  let f (x : S) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun j : Fin k => ∑ i ∈ A j, z x i)
  refine ⟨f, ?_⟩
  intro x y
  let w (i : Fin n) := z x i - z y i
  have E : dist x y ^ 2 = ∑ i, (w i)^2 := metric x y
  have block (j : Fin k) :
      (5/12 : ℝ)*(∑ i ∈ A j, (w i)^2) ≤ (∑ i ∈ A j, w i)^2 ∧
      (∑ i ∈ A j, w i)^2 ≤ (5/3 : ℝ)*(∑ i ∈ A j, (w i)^2) := by
    apply And.right (a := (∑ i ∈ A j, (w i)^2) ≤
      (16/15 : ℝ)*(∑ i ∈ A j, |w i|)^2)
    apply And.right (a := |∑ i ∈ A j, w i| ≤ (4/3 : ℝ)*(∑ i ∈ A j, |w i|))
    apply grid_fin_energy w (A j) _ _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (fun i hi' => Finset.single_le_sum (f := fun v => |w v|) (fun _ _ => abs_nonneg _) hi')
    intro u hu v hv huv
    have huc : color u = j := (Finset.mem_filter.mp hu).2
    have hvc : color v = j := (Finset.mem_filter.mp hv).2
    have hec : c u = c v := congrArg Fin.val (huc.trans hvc.symm)
    rcases chord x y u with H | Hu
    · exact Or.inl (by simp [w, H])
    rcases chord x y v with H | Hv
    · exact Or.inr (by simp [w, H])
    rcases hcc u (Finset.mem_univ _) v (Finset.mem_univ _) huv hec with H | H
    · exact Or.inl ((Hu.2.trans H.le).trans Hv.1)
    · exact Or.inr ((Hv.2.trans H.le).trans Hu.1)
  have L := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (block j).1)
  have U := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (block j).2)
  rw [← Finset.mul_sum, regroup] at L U
  have delta (j : Fin k) : f x j - f y j = ∑ i ∈ A j, w i := by
    change (∑ i ∈ A j, z x i) - (∑ i ∈ A j, z y i) = ∑ i ∈ A j, (z x i - z y i)
    rw [Finset.sum_sub_distrib]
  have G : dist (f x) (f y)^2 = ∑ j, (∑ i ∈ A j, w i)^2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
    simp only [Real.dist_eq, Real.norm_eq_abs, sq_abs, delta]
  have hs : Real.sqrt (5/12 : ℝ)^2 = (5/12 : ℝ) := Real.sq_sqrt (by norm_num)
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) dist_nonneg).mp
    rw [mul_pow, hs, E, G]
    exact L
  · apply (sq_le_sq₀ dist_nonneg (show 0 ≤ 2*Real.sqrt (5/12 : ℝ)*dist x y by positivity)).mp
    rw [mul_pow, mul_pow, hs, E, G]
    linarith only [U]



end Problem
