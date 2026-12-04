```lean
namespace ClusterChart

variable {E V : Type*} [MetricSpace E] [NormedAddCommGroup V]

structure LocalSplit (X : Finset E) (V : Type*) [NormedAddCommGroup V] (c : ℝ) where
  R : Finset E
  p : E → E
  K : E → Finset E
  maps : ∀ x ∈ X, p x ∈ R
  fixes : ∀ u ∈ R, u ∈ X ∧ p u = u
  proper : ∀ u ∈ R, K u ⊆ X ∧ K u ≠ X
  fiber : ∀ u ∈ R, ∀ x, x ∈ K u ↔ x ∈ X ∧ p x = u
  gap : ∀ u ∈ R, ∀ a ∈ K u, ∀ b ∈ K u, ∀ t ∈ K u, ∀ z ∈ X, z ∉ K u →
    8 * dist a b ≤ dist t z
  g : E → V
  chart : ∀ u ∈ R, ∀ v ∈ R, c * dist u v ≤ dist (g u) (g v) ∧
    dist (g u) (g v) ≤ dist u v

def DiamBound (X : Finset E) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ x ∈ X, ∀ y ∈ X, dist x y ≤ r

noncomputable def blockWeight (m j : ℕ) : ℝ :=
  (1 / 8 : ℝ)^j / (1 - (1 / 8 : ℝ)^(m+1))

theorem block_denom_pos (m : ℕ) : 0 < 1 - (1 / 8 : ℝ)^(m+1) :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))

theorem blockWeight_nonneg (m j : ℕ) : 0 ≤ blockWeight m j :=
  div_nonneg (by positivity) (block_denom_pos m).le

theorem blockWeight_wrap (m : ℕ) :
    1 + blockWeight m m / 8 = blockWeight m 0 := by
  have H := (block_denom_pos m).ne'
  unfold blockWeight
  field_simp [H]
  <;> rw [pow_succ (1 / 8 : ℝ) m] <;> ring

theorem blockWeight_next (m j : ℕ) :
    blockWeight m j / 8 = blockWeight m (j+1) := by
  unfold blockWeight
  rw [pow_succ]
  ring

theorem blockWeight_sum (m : ℕ) :
    (∑ j : Fin (m+1), blockWeight m j.val) = 8 / 7 := by
  have geom (n : ℕ) :
      (1 - 1 / 8 : ℝ) * (∑ j : Fin n, (1 / 8 : ℝ)^j.val) = 1 - (1 / 8 : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [mul_add, ih, pow_succ]
      ring
  simp only [blockWeight, ← Finset.sum_div]
  apply (div_eq_iff (block_denom_pos m).ne').mpr
  linarith only [geom (m+1)]

def rollBlock {m : ℕ} (a : V) (u : Fin (m+1) → V) : Fin (m+1) → V :=
  Fin.cases (a + u (Fin.last m)) (fun j => u j.castSucc)

def blockCost {n : ℕ} (u v : Fin n → V) : ℝ := ∑ j, dist (u j) (v j)

theorem rollBlock_cost {m : ℕ} (a b : V) (u v : Fin (m+1) → V) :
    blockCost (rollBlock a u) (rollBlock b v) ≤ dist a b + blockCost u v := by
  unfold blockCost
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j => dist (u j) (v j))]
  simp only [rollBlock, Fin.cases_zero, Fin.cases_succ]
  linarith only [dist_add_add_le a (u (Fin.last m)) b (v (Fin.last m))]

theorem rollBlock_keep {m : ℕ} (a : V) (u v : Fin (m+1) → V) (i : Fin (m+1)) :
    ∃ j, dist (rollBlock a u j) (rollBlock a v j) = dist (u i) (v i) := by
  refine Fin.lastCases ?_ (fun t => ?_) i
  · refine ⟨0, ?_⟩
    change dist (a + u _) (a + v _) = _
    simp [dist_eq_norm]
  · exact ⟨t.succ, rfl⟩

theorem rollBlock_envelope {m : ℕ} (a : V) (u : Fin (m+1) → V) {r s : ℝ}
    (ha : ‖a‖ ≤ r) (hs : 8*s ≤ r)
    (hu : ∀ j, ‖u j‖ ≤ blockWeight m j.val * s) :
    ∀ j, ‖rollBlock a u j‖ ≤ blockWeight m j.val * r := by
  have scaled (j : Fin (m+1)) : ‖u j‖ ≤ (blockWeight m j.val / 8) * r := by
    have H := mul_le_mul_of_nonneg_left hs (blockWeight_nonneg m j.val)
    linarith only [H, hu j]
  refine Fin.cases ?_ (fun i => ?_)
  · change ‖a + u (Fin.last m)‖ ≤ blockWeight m 0 * r
    rw [← blockWeight_wrap, add_mul, one_mul]
    exact (norm_add_le ..).trans (add_le_add ha (scaled (Fin.last m)))
  · change ‖u i.castSucc‖ ≤ blockWeight m (i.val+1) * r
    simpa only [Fin.val_castSucc, blockWeight_next] using scaled i.castSucc

theorem blockCost_envelope {m : ℕ} (u v : Fin (m+1) → V) {r s : ℝ}
    (hu : ∀ j, ‖u j‖ ≤ blockWeight m j.val * r)
    (hv : ∀ j, ‖v j‖ ≤ blockWeight m j.val * s) :
    blockCost u v ≤ (8/7 : ℝ) * (r+s) := by
  calc
    _ ≤ ∑ j : Fin (m+1), blockWeight m j.val * (r+s) := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_add, dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (hu j) (hv j))
    _ = _ := by rw [← Finset.sum_mul, blockWeight_sum]

theorem rollBlock_split {m : ℕ} (a b : V) (u v : Fin (m+1) → V)
    {c d : ℝ} (hd : 0 ≤ d) (hm : blockWeight m m ≤ c)
    (hlo : (3/4 : ℝ)*c*d ≤ dist a b) (hup : dist a b ≤ (5/4 : ℝ)*d)
    (hu : ∀ j, ‖u j‖ ≤ blockWeight m j.val * (d/8))
    (hv : ∀ j, ‖v j‖ ≤ blockWeight m j.val * (d/8)) :
    blockCost (rollBlock a u) (rollBlock b v) ≤ (43/28 : ℝ)*d ∧
      c/2*d ≤ dist (rollBlock a u 0) (rollBlock b v 0) := by
  constructor
  · linarith only [rollBlock_cost a b u v, blockCost_envelope u v hu hv, hup]
  · let i := Fin.last m
    have T := dist_triangle a (a + u i) b
    have S := dist_triangle (a + u i) (b + v i) b
    have A : dist a (a + u i) = ‖u i‖ := by simp [dist_eq_norm]
    have B : dist (b + v i) b = ‖v i‖ := by simp [dist_eq_norm]
    have U : ‖u i‖ ≤ blockWeight m m * (d/8) := hu i
    have W : ‖v i‖ ≤ blockWeight m m * (d/8) := hv i
    have H := mul_le_mul_of_nonneg_right hm hd
    change c/2*d ≤ dist (a + u i) (b + v i)
    linarith only [T, S, A, B, U, W, H, hlo]

structure ChartBounds (X : Finset E) (c : ℝ) (m : ℕ)
    (F : E → Fin (m+1) → V) : Prop where
  env : ∀ x ∈ X, ∀ r, DiamBound X r → ∀ j,
    ‖F x j‖ ≤ blockWeight m j.val * r
  pair : ∀ x ∈ X, ∀ y ∈ X,
    blockCost (F x) (F y) ≤ (43/28 : ℝ)*dist x y ∧
      ∃ j, c/2*dist x y ≤ dist (F x j) (F y j)

theorem glue_cluster_blocks (T : Finset E) (c : ℝ) (hc : 0 ≤ c) (m : ℕ)
    (hm : blockWeight m m ≤ c)
    (hs : ∀ X ⊆ T, 1 < X.card → Nonempty (LocalSplit X V c)) :
    ∃ F : E → Fin (m+1) → V, ChartBounds T c m F := by
  classical
  suffices main : ∀ n : ℕ, ∀ X : Finset E, X ⊆ T → X.card = n →
      ∃ F : E → Fin (m+1) → V, ChartBounds X c m F from
    main _ T (fun _ h => h) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X hXT hn
    by_cases h : 1 < X.card
    · obtain ⟨s⟩ := hs X hXT h
      obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
      have recChild (u : E) : ∃ f : E → Fin (m+1) → V,
          u ∈ s.R → ChartBounds (s.K u) c m f := by
        by_cases hu : u ∈ s.R
        · obtain ⟨hsub, hne⟩ := s.proper u hu
          have hlt : (s.K u).card < n := by
            rw [← hn]
            by_contra! hge
            exact hne (Finset.eq_of_subset_of_card_le hsub hge)
          obtain ⟨f, hf⟩ := ih _ hlt (s.K u) (fun _ hx => hXT (hsub hx)) rfl
          exact ⟨f, fun _ => hf⟩
        · exact ⟨fun _ _ => 0, fun hmem => (hu hmem).elim⟩
      choose f hf using recChild
      let inc (x : E) := s.g (s.p x) - s.g (s.p o)
      let F (x : E) := rollBlock (inc x) (f (s.p x) x)
      have member {x : E} (hx : x ∈ X) : x ∈ s.K (s.p x) :=
        (s.fiber _ (s.maps _ hx) x).mpr ⟨hx, rfl⟩
      have repmem {x : E} (hx : x ∈ X) : s.p x ∈ s.K (s.p x) :=
        (s.fiber _ (s.maps _ hx) _).mpr (s.fixes _ (s.maps _ hx))
      have small {x z : E} (hx : x ∈ X) (hz : z ∈ X) (hno : z ∉ s.K (s.p x)) :
          DiamBound (s.K (s.p x)) (dist x z / 8) := by
        refine ⟨by positivity, fun a ha b hb => ?_⟩
        linarith only [s.gap _ (s.maps _ hx) a ha b hb x (member hx) z hz hno]
      refine ⟨F, ⟨?_, ?_⟩⟩
      · intro x hx r hr
        have hu := s.maps _ hx
        have hv := s.maps _ ho
        obtain ⟨z, hz, hno⟩ : ∃ z ∈ X, z ∉ s.K (s.p x) := by
          by_contra! hall
          exact (s.proper _ hu).2 (Finset.ext fun a => ⟨fun h => (s.proper _ hu).1 h, hall a⟩)
        apply rollBlock_envelope _ _ (s := dist x z / 8)
        · change ‖s.g (s.p x) - s.g (s.p o)‖ ≤ r
          rw [← dist_eq_norm]
          exact (s.chart _ hu _ hv).2.trans (hr.2 _ (s.fixes _ hu).1 _ (s.fixes _ hv).1)
        · linarith only [hr.2 x hx z hz]
        · exact (hf _ hu).env x (member hx) _ (small hx hz hno)
      · intro x hx y hy
        have hu := s.maps _ hx
        have hv := s.maps _ hy
        by_cases he : s.p x = s.p y
        · have hxK := member hx
          have hyK : y ∈ s.K (s.p x) := he ▸ member hy
          obtain ⟨hupp, j, hj⟩ := (hf _ hu).pair x hxK y hyK
          have hi : inc y = inc x := by simp only [inc, he]
          change blockCost (rollBlock (inc x) _) (rollBlock (inc y) _) ≤ _ ∧ _
          have hr := rollBlock_cost (inc x) (inc x) (f (s.p x) x) (f (s.p x) y)
          obtain ⟨i, hi'⟩ := rollBlock_keep (inc x) (f (s.p x) x) (f (s.p x) y) j
          constructor
          · simpa only [hi, ← he, dist_self, zero_add] using
              (show blockCost (rollBlock (inc x) (f (s.p x) x))
                (rollBlock (inc x) (f (s.p x) y)) ≤ _ from
                hr.trans (by simpa using hupp))
          · refine ⟨i, ?_⟩
            simpa only [F, hi, ← he] using (hj.trans_eq hi'.symm)
        · have sy := small hx hy (fun h => he (((s.fiber _ hu _).mp h).2.symm))
          have sx := small hy hx (fun h => he (((s.fiber _ hv _).mp h).2))
          rw [dist_comm y x] at sx
          have devx := sy.2 x (member hx) (s.p x) (repmem hx)
          have devy := sx.2 y (member hy) (s.p y) (repmem hy)
          have walk (a b u v : E) : dist a b ≤ dist a u + dist u v + dist b v := by
            have A := dist_triangle a u b
            have B := dist_triangle u v b
            rw [dist_comm v b] at B
            linarith
          have W := walk (s.p x) (s.p y) x y
          rw [dist_comm (s.p x) x, dist_comm (s.p y) y] at W
          have low : (3/4 : ℝ)*dist x y ≤ dist (s.p x) (s.p y) := by
            linarith only [walk x y (s.p x) (s.p y), devx, devy]
          have eqi : dist (inc x) (inc y) = dist (s.g (s.p x)) (s.g (s.p y)) := by
            simp only [inc, dist_eq_norm]
            congr 1
            abel
          obtain ⟨L, U⟩ := s.chart _ hu _ hv
          have hlo : (3/4 : ℝ)*c*dist x y ≤ dist (inc x) (inc y) := by
            linarith only [mul_le_mul_of_nonneg_left low hc, L, eqi]
          have hup : dist (inc x) (inc y) ≤ (5/4 : ℝ)*dist x y := by
            linarith only [eqi, U, W, devx, devy]
          obtain ⟨A, B⟩ := rollBlock_split (inc x) (inc y) _ _ dist_nonneg hm hlo hup
            ((hf _ hu).env x (member hx) _ sy) ((hf _ hv).env y (member hy) _ sx)
          exact ⟨A, 0, B⟩
    · refine ⟨fun _ _ => 0, ⟨?_, ?_⟩⟩
      · intro x hx r hr j
        simpa using mul_nonneg (blockWeight_nonneg m j.val) hr.1
      · intro x hx y hy
        have he := Finset.card_le_one.mp (Nat.le_of_not_gt h) x hx y hy
        subst y
        exact ⟨by simp [blockCost], 0, by simp⟩

end ClusterChart
```
