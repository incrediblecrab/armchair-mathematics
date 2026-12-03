```lean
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
    have ai : k.val = a ↔ k = i := ⟨Fin.ext, fun e => congrArg Fin.val e⟩
    have bj : k.val = b ↔ k = j := ⟨Fin.ext, fun e => congrArg Fin.val e⟩
    rw [ai, bj]
    by_cases ki : k = i <;> by_cases kj : k = j
    · exact (ij (ki.symm.trans kj)).elim
    all_goals norm_num [ki, kj, Real.dist_eq]
  simp_rw [term]
  simp [Finset.sum_add_distrib]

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
```
