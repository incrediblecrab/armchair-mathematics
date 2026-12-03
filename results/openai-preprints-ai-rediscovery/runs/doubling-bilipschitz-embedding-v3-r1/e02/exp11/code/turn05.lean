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

theorem reuse_packing {X : Type*} [PseudoMetricSpace X] (b : ℕ)
    (hd : ∀ x : X, ∀ R : ℝ, 0 < R →
      ∃ C : Finset X, C.card ≤ b ∧ ∀ y : X, dist y x < R →
        ∃ c ∈ C, dist y c < R / 2)
    (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∀ (x : X) (F : Finset X), (∀ y ∈ F, dist y x < (2 : ℝ)^n * r) →
      (∀ y ∈ F, ∀ z ∈ F, y ≠ z → 2*r ≤ dist y z) → F.card ≤ b^n := by
  classical
  induction n with
  | zero =>
    intro x F hball hsep
    simp only [pow_zero, one_mul] at hball
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro y hy z hz
    by_contra hne
    have ht := dist_triangle y x z
    rw [dist_comm x z] at ht
    linarith [hsep y hy z hz hne, hball y hy, hball z hz]
  | succ n ih =>
    intro x F hball hsep
    obtain ⟨C, hC, hcov⟩ := hd x ((2 : ℝ)^(n+1)*r) (by positivity)
    let piece (c : X) := F.filter (fun y => dist y c < (2 : ℝ)^n*r)
    have sub : F ⊆ C.biUnion piece := by
      intro y hy
      obtain ⟨c, hc, hyc⟩ := hcov y (hball y hy)
      refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      rw [pow_succ] at hyc
      linarith
    have small (c : X) : (piece c).card ≤ b^n := by
      apply ih c
      · intro y hy
        exact (Finset.mem_filter.mp hy).2
      · intro y hy z hz
        exact hsep y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1
    calc
      F.card ≤ (C.biUnion piece).card := Finset.card_le_card sub
      _ ≤ ∑ c ∈ C, (piece c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b^n := Finset.sum_le_sum (fun c _ => small c)
      _ = C.card * b^n := by simp
      _ ≤ b * b^n := Nat.mul_le_mul_right _ hC
      _ = b^(n+1) := by rw [pow_succ, Nat.mul_comm]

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

theorem reuse_scale_sum {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set X) (h v : X → X → ℝ) (hh : ∀ x y, 0 ≤ h x y)
    (L : ℝ) (hL : 0 ≤ L)
    (labels : ∀ r : ℝ, 0 < r → ∃ l : X → E,
      ∀ x ∈ S, ∀ y ∈ S,
        (l x = l y ∨ ‖l x - l y‖ = L) ∧
        (h x y ≤ 2*r → v x y < 4*r → (l x = l y ↔ v x y < r)))
    (t : ℝ) (ht : 0 < t) (n : ℕ) :
    ∃ g : X → E, ∀ x ∈ S, ∀ y ∈ S,
      ‖g x - g y‖ ≤ L * (4^n*t) / 3 ∧
      ‖g x - g y‖ ≤ 4*L/3 * max (v x y) (h x y/2) ∧
      (t ≤ v x y → v x y < 4^n*t → h x y ≤ v x y/2 →
        L/6 * v x y ≤ ‖g x - g y‖) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro x hx y hy
    simp only [sub_self, norm_zero, pow_zero, one_mul]
    have hm : 0 ≤ max (v x y) (h x y / 2) :=
      (div_nonneg (hh x y) (by norm_num)).trans (le_max_right ..)
    exact ⟨by positivity, by positivity, fun a b => (not_lt_of_ge a b).elim⟩
  | succ n ih =>
    let R : ℝ := 4^n*t
    have hR : 0 < R := by dsimp [R]; positivity
    have hn : (4:ℝ)^(n+1)*t = 4*R := by dsimp [R]; ring
    obtain ⟨g, hg⟩ := ih
    obtain ⟨l, hl⟩ := labels R hR
    refine ⟨fun x => g x + R • l x, ?_⟩
    intro x hx y hy
    obtain ⟨cap, upper, lower⟩ := hg x hx y hy
    change ‖g x - g y‖ ≤ L*R/3 at cap
    obtain ⟨discrete, localMatch⟩ := hl x hx y hy
    rw [add_sub_add_comm, ← smul_sub, hn]
    have stepnorm : ‖R • (l x - l y)‖ = R * ‖l x - l y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have stepLe : ‖R • (l x - l y)‖ ≤ R*L := by
      rw [stepnorm]
      apply mul_le_mul_of_nonneg_left _ hR.le
      rcases discrete with eq | eq
      · simpa [eq] using hL
      · exact eq.le
    have tri := norm_add_le (g x - g y) (R • (l x - l y))
    have cap' : ‖g x - g y + R • (l x - l y)‖ ≤ L*(4*R)/3 := by
      linarith only [cap, stepLe, tri]
    refine ⟨cap', ?_, ?_⟩
    · by_cases eq : l x = l y
      · simpa [eq] using upper
      · have hm : R ≤ max (v x y) (h x y / 2) := by
          by_contra! hlt
          obtain ⟨vlt, hlt⟩ := max_lt_iff.mp hlt
          exact eq ((localMatch (by linarith) (by linarith)).2 vlt)
        have prod := mul_le_mul_of_nonneg_left hm hL
        linarith only [cap', prod]
    · intro tv v4 hv
      have hh' : h x y ≤ 2*R := by linarith
      have hm := localMatch hh' v4
      by_cases small : v x y < R
      · simpa [hm.2 small] using lower tv small hv
      · have ne : l x ≠ l y := fun eq => small (hm.1 eq)
        have norml := discrete.resolve_left ne
        have rev : ‖R • (l x - l y)‖ ≤
            ‖g x - g y + R • (l x - l y)‖ + ‖g x - g y‖ := by
          calc
            _ = ‖(g x - g y + R • (l x - l y)) - (g x - g y)‖ := by
              congr 1
              abel
            _ ≤ _ := norm_sub_le ..
        rw [stepnorm, norml] at rev
        have prod := mul_le_mul_of_nonneg_left v4.le hL
        linarith only [cap, rev, prod]

noncomputable def reuseBasis {B : ℕ} (a : ℕ) : EuclideanSpace ℝ (Fin B) :=
  WithLp.toLp 2 (fun i : Fin B => if i.val = a then (1:ℝ) else 0)

theorem reuseBasis_gap {B a b : ℕ} (ha : a < B) (hb : b < B) (hne : a ≠ b) :
    ‖reuseBasis (B := B) a - reuseBasis b‖ = Real.sqrt 2 := by
  classical
  let i : Fin B := ⟨a, ha⟩
  let j : Fin B := ⟨b, hb⟩
  have ij : i ≠ j := fun e => hne (congrArg Fin.val e)
  rw [← dist_eq_norm, EuclideanSpace.dist_eq]
  congr 1
  have term (k : Fin B) :
      dist ((reuseBasis a : EuclideanSpace ℝ (Fin B)) k) ((reuseBasis b) k)^2 =
        (if k = i then (1:ℝ) else 0) + (if k = j then 1 else 0) := by
    change dist (if k.val = a then (1:ℝ) else 0) (if k.val = b then (1:ℝ) else 0)^2 = _
    have ai : k.val = a ↔ k = i := by
      change k.val = i.val ↔ k = i
      exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    have bj : k.val = b ↔ k = j := by
      change k.val = j.val ↔ k = j
      exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
    by_cases ki : k = i
    · have ka : k.val = a := ai.mpr ki
      have kj : k ≠ j := fun e => ij (ki.symm.trans e)
      have kb : k.val ≠ b := fun e => kj (bj.mp e)
      simp only [if_pos ka, if_neg kb, if_pos ki, if_neg kj] <;> norm_num [Real.dist_eq]
    · have ka : k.val ≠ a := fun e => ki (ai.mp e)
      by_cases kj : k = j
      · have kb : k.val = b := bj.mpr kj
        simp only [if_neg ka, if_pos kb, if_neg ki, if_pos kj] <;> norm_num [Real.dist_eq]
      · have kb : k.val ≠ b := fun e => kj (bj.mp e)
        simp only [if_neg ka, if_neg kb, if_neg ki, if_neg kj] <;> norm_num [Real.dist_eq]
  simp_rw [term]
  simp [Finset.sum_add_distrib] <;> norm_num

noncomputable def reuseUnit {B : ℕ} (a : ℕ) : EuclideanSpace ℝ (Fin B) :=
  (Real.sqrt 2)⁻¹ • reuseBasis a

theorem reuseUnit_gap {B a b : ℕ} (ha : a < B) (hb : b < B) (hne : a ≠ b) :
    ‖reuseUnit (B := B) a - reuseUnit b‖ = 1 := by
  have pos : 0 < Real.sqrt 2 := by positivity
  unfold reuseUnit
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
    reuseBasis_gap ha hb hne, inv_mul_cancel₀ pos.ne']

noncomputable def reuseJoin {B : ℕ} (s : ℝ) (g : EuclideanSpace ℝ (Fin B)) :
    EuclideanSpace ℝ (Fin (B+1)) :=
  WithLp.toLp 2 (Fin.cons s (fun i => g i))

theorem reuseJoin_sq {B : ℕ} (s t : ℝ) (g f : EuclideanSpace ℝ (Fin B)) :
    dist (reuseJoin s g) (reuseJoin t f)^2 = |s-t|^2 + ‖g-f‖^2 := by
  rw [← dist_eq_norm, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    Fin.sum_univ_succ]
  change dist s t ^ 2 + _ = _
  rfl

theorem reuse_scales {ι : Type*} (F : Finset ι) (v : ι → ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∃ n : ℕ, ∀ i ∈ F, 0 < v i →
      t ≤ v i ∧ v i < 4^n*t := by
  classical
  let A := insert (1 : ℝ) ((F.image v).filter (fun z => 0 < z))
  have ne : A.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let t := A.min' ne
  have ht : 0 < t := by
    have hm : t ∈ A := Finset.min'_mem ..
    rcases Finset.mem_insert.mp hm with e | e
    · rw [e]; norm_num
    · exact (Finset.mem_filter.mp e).2
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A.max' ne / t) (show (1:ℝ) < 4 by norm_num)
  refine ⟨t, ht, n, ?_⟩
  intro i hi hv
  have mem : v i ∈ A := Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi, hv⟩)
  exact ⟨Finset.min'_le _ _ mem, (Finset.le_max' _ _ mem).trans_lt ((div_lt_iff₀ ht).mp hn)⟩

theorem reuse_numeric (h v w d e : ℝ) (hh : 0 ≤ h) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hd : 0 ≤ d) (he : 0 ≤ e) (ds : d^2 = h^2+v^2) (es : e^2 = h^2+w^2)
    (upper : w ≤ 4/3 * max v (h/2)) (lower : h ≤ v/2 → 1/6*v ≤ w) :
    1/6*d ≤ e ∧ e ≤ 4/3*d := by
  constructor
  · by_contra! bad
    have fail := mul_self_lt_mul_self he bad
    by_cases c : h ≤ v/2
    · have sq := mul_self_le_mul_self (show 0 ≤ 1/6*v by positivity) (lower c)
      nlinarith only [fail, sq, ds, es, sq_nonneg h]
    · have sq := mul_self_le_mul_self hv (show v ≤ 2*h by linarith)
      nlinarith only [fail, sq, ds, es, sq_nonneg h, sq_nonneg w]
  · by_contra! bad
    have fail := mul_self_lt_mul_self (show 0 ≤ 4/3*d by positivity) bad
    rcases le_total (h/2) v with c | c
    · rw [max_eq_left c] at upper
      nlinarith only [fail, mul_self_le_mul_self hw upper, ds, es, sq_nonneg h]
    · rw [max_eq_right c] at upper
      nlinarith only [fail, mul_self_le_mul_self hw upper, ds, es, sq_nonneg h, sq_nonneg v]

theorem reuse_globalize {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    [ProperSpace E] (a U : ℝ) (hU : 0 ≤ U)
    (hfinite : ∀ F : Finset X, ∃ f : X → E, ∀ x ∈ F, ∀ y ∈ F,
      a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y) :
    ∃ f : X → E, ∀ x y,
      a * dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ U * dist x y := by
  classical
  by_cases hx : Nonempty X
  · let o := hx.some
    let K (x : X) := Metric.closedBall (0:E) (U * dist x o)
    letI : ∀ x, CompactSpace (K x) := fun x =>
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) (U * dist x o))
    let Y := (x : X) → K x
    let G (p : X × X) : Set Y := {f |
      a * dist p.1 p.2 ≤ dist (f p.1).val (f p.2).val ∧
      dist (f p.1).val (f p.2).val ≤ U * dist p.1 p.2}
    have closed (p : X × X) : IsClosed (G p) := by
      have c (x : X) : Continuous (fun f : Y => (f x).val) :=
        continuous_subtype_val.comp (continuous_apply x)
      exact (isClosed_le continuous_const ((c _).dist (c _))).inter
        (isClosed_le ((c _).dist (c _)) continuous_const)
    have feasible (t : Finset (X × X)) : ∃ f : Y, ∀ p ∈ t, f ∈ G p := by
      let F := insert o ((t.image Prod.fst) ∪ (t.image Prod.snd))
      obtain ⟨u, hu⟩ := hfinite F
      have ho : o ∈ F := Finset.mem_insert_self ..
      let f (x : X) : K x := if hx : x ∈ F then ⟨u x - u o, by
        change dist (u x - u o) 0 ≤ U * dist x o
        rw [dist_zero_right, ← dist_eq_norm]
        exact (hu x hx o ho).2⟩ else ⟨0, by
        change dist (0:E) 0 ≤ U * dist x o
        rw [dist_self]
        exact mul_nonneg hU dist_nonneg⟩
      refine ⟨f, ?_⟩
      intro p hp
      have h₁ : p.1 ∈ F := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp))
      have h₂ : p.2 ∈ F := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp))
      have eq : dist (f p.1).val (f p.2).val = dist (u p.1) (u p.2) := by
        simp only [f, dif_pos h₁, dif_pos h₂, dist_eq_norm]
        congr 1 <;> abel
      change _ ≤ dist (f p.1).val (f p.2).val ∧ dist (f p.1).val (f p.2).val ≤ _
      rw [eq]
      exact hu _ h₁ _ h₂
    have ok : ∃ f : Y, ∀ p, f ∈ G p := by
      by_contra! hfail
      have cov : Set.univ ⊆ ⋃ p, (G p)ᶜ := by
        intro f _
        obtain ⟨p, hp⟩ := hfail f
        exact Set.mem_iUnion.mpr ⟨p, hp⟩
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun p => (closed p).isOpen_compl) cov
      obtain ⟨f, hf⟩ := feasible t
      obtain ⟨p, hp⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ f))
      obtain ⟨hpt, hn⟩ := Set.mem_iUnion.mp hp
      exact hn (hf p hpt)
    obtain ⟨f, hf⟩ := ok
    exact ⟨fun x => (f x).val, fun x y => hf (x,y)⟩
  · exact ⟨fun _ => 0, fun x => (hx ⟨x⟩).elim⟩

theorem reuse_from_labels {X : Type*} [PseudoMetricSpace X]
    (s : X → ℝ) (v : X → X → ℝ) (hv : ∀ x y, 0 ≤ v x y)
    (prod : ∀ x y, dist x y ^ 2 = |s x - s y|^2 + v x y ^ 2)
    (B : ℕ) (labels : ∀ r : ℝ, 0 < r → ∀ F : Finset X,
      ∃ c : X → ℕ, (∀ x ∈ F, c x < B) ∧
        ∀ x ∈ F, ∀ y ∈ F, |s x - s y| ≤ 2*r → v x y < 4*r →
          (c x = c y ↔ v x y < r)) :
    ∃ f : X → EuclideanSpace ℝ (Fin (B+1)), ∀ x y,
      1/6 * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 4/3 * dist x y := by
  classical
  apply reuse_globalize _ _ (by norm_num)
  intro F
  have labs (r : ℝ) (hr : 0 < r) : ∃ l : X → EuclideanSpace ℝ (Fin B),
      ∀ x ∈ (F : Set X), ∀ y ∈ (F : Set X),
        (l x = l y ∨ ‖l x - l y‖ = 1) ∧
        (|s x - s y| ≤ 2*r → v x y < 4*r → (l x = l y ↔ v x y < r)) := by
    obtain ⟨c, hc, matchC⟩ := labels r hr F
    refine ⟨fun x => reuseUnit (c x), ?_⟩
    intro x hx y hy
    by_cases eq : c x = c y
    · have same := congrArg (reuseUnit (B := B)) eq
      exact ⟨Or.inl same, fun h w => ⟨fun _ => (matchC x hx y hy h w).1 eq, fun _ => same⟩⟩
    · have gap := reuseUnit_gap (hc x hx) (hc y hy) eq
      have ne : reuseUnit (B := B) (c x) ≠ reuseUnit (c y) := by
        intro e
        simp [e] at gap
      exact ⟨Or.inr gap, fun h w => ⟨fun e => (ne e).elim,
        fun z => (eq ((matchC x hx y hy h w).2 z)).elim⟩⟩
  obtain ⟨t, ht, n, hsc⟩ := reuse_scales (F ×ˢ F) (fun p => v p.1 p.2)
  obtain ⟨g, hg⟩ := reuse_scale_sum (F : Set X) (fun x y => |s x - s y|) v
    (fun _ _ => abs_nonneg _) 1 (by norm_num) labs t ht n
  refine ⟨fun x => reuseJoin (s x) (g x), ?_⟩
  intro x hx y hy
  obtain ⟨_, up, low⟩ := hg x hx y hy
  apply reuse_numeric _ _ _ _ _ (abs_nonneg _) (hv x y) (norm_nonneg _)
    dist_nonneg dist_nonneg (prod x y) (reuseJoin_sq ..) (by simpa only [mul_one] using up)
  intro h
  by_cases pos : 0 < v x y
  · have hs := hsc (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩) pos
    exact low hs.1 hs.2 h
  · linarith [norm_nonneg (g x - g y)]

theorem reuse_line_ultrametric {X : Type*} [PseudoMetricSpace X] (b : ℕ)
    (hd : ∀ x : X, ∀ R : ℝ, 0 < R →
      ∃ C : Finset X, C.card ≤ b ∧ ∀ y : X, dist y x < R →
        ∃ c ∈ C, dist y c < R / 2)
    (s : X → ℝ) (v : X → X → ℝ) (hv : ∀ x y, 0 ≤ v x y)
    (vs : ∀ x y, v x y = v y x)
    (vu : ∀ x y z, v x z ≤ max (v x y) (v y z))
    (prod : ∀ x y, dist x y ^ 2 = |s x - s y|^2 + v x y ^ 2) :
    ∃ f : X → EuclideanSpace ℝ (Fin (b^4+1)), ∀ x y,
      1/6 * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ 4/3 * dist x y := by
  have vl (x y : X) : v x y ≤ dist x y := by
    by_contra! bad
    have fail := mul_self_lt_mul_self (show 0 ≤ dist x y from dist_nonneg) bad
    nlinarith only [fail, prod x y, sq_nonneg (|s x - s y|)]
  have du (x y : X) : dist x y ≤ |s x - s y| + v x y := by
    by_contra! bad
    have fail := mul_self_lt_mul_self (add_nonneg (abs_nonneg _) (hv x y)) bad
    nlinarith only [fail, prod x y, mul_nonneg (abs_nonneg (s x - s y)) (hv x y)]
  apply reuse_from_labels s v hv prod (b^4)
  intro r hr F
  refine reuse_local_labels s v vs vu vl du r hr (b^4) ?_ F
  intro x W ball sep
  apply reuse_packing b hd (r/2) (by linarith) 4 x W
  · intro y hy
    calc
      dist y x < 8*r := ball y hy
      _ = (2:ℝ)^4 * (r/2) := by ring
  · intro y hy z hz hne
    calc
      2*(r/2) = r := by ring
      _ ≤ dist y z := sep y hy z hz hne

theorem reuse_subclass (S : Set RealL2) (b : ℕ) (hd : DoublingAtMost S b)
    (s : S → ℝ) (v : S → S → ℝ) (hv : ∀ x y, 0 ≤ v x y)
    (vs : ∀ x y, v x y = v y x)
    (vu : ∀ x y z, v x z ≤ max (v x y) (v y z))
    (prod : ∀ x y, dist x y ^ 2 = |s x - s y|^2 + v x y ^ 2) :
    AdmitsBiLipschitzEmbedding S (b^4+1) := by
  obtain ⟨f, hf⟩ := reuse_line_ultrametric (X := S) b hd s v hv vs vu prod
  refine ⟨f, 1/6, by norm_num, 8, by norm_num, ?_⟩
  intro x y
  refine ⟨(hf x y).1, ?_⟩
  calc
    dist (f x) (f y) ≤ 4/3 * dist x y := (hf x y).2
    _ = 8 * (1/6 : ℝ) * dist x y := by ring



end Problem
