```lean
def parallelDisk_scale (n : ℕ) : ℝ := 4 / (2 : ℝ) ^ n

theorem parallelDisk_scale_pos (n : ℕ) : 0 < parallelDisk_scale n := by
  unfold parallelDisk_scale
  positivity

theorem parallelDisk_scale_add (n i : ℕ) :
    parallelDisk_scale (n + i) = parallelDisk_scale n / (2 : ℝ) ^ i := by
  simp only [parallelDisk_scale, pow_add, div_div]

theorem parallelDisk_scale_anti : Antitone parallelDisk_scale := by
  apply antitone_nat_of_succ_le
  intro n
  rw [parallelDisk_scale_add, pow_one]
  linarith [parallelDisk_scale_pos n]

theorem parallelDisk_extend {X : Type*} [MetricSpace X] (δ : ℝ) (hδ : 0 < δ)
    (A B : Finset X)
    (hB : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → δ ≤ dist u v) :
    ∃ C : Finset X, B ⊆ C ∧
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → δ ≤ dist u v) ∧
      ∀ x ∈ A, ∃ y ∈ C, dist x y < δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨B, fun _ h => h, hB, by simp⟩
  | insert x A hx ih =>
    obtain ⟨C, hBC, hC, hcov⟩ := ih
    by_cases hnear : ∃ y ∈ C, dist x y < δ
    · refine ⟨C, hBC, hC, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hnear
      · exact hcov z hz
    · have hgap (y : X) (hy : y ∈ C) : δ ≤ dist x y :=
        le_of_not_gt fun h => hnear ⟨y, hy, h⟩
      refine ⟨insert x C, fun z hz => Finset.mem_insert_of_mem (hBC hz), ?_, ?_⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with rfl | hu
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (huv rfl).elim
          · exact hgap v hv
        · rcases Finset.mem_insert.mp hv with rfl | hv
          · simpa only [dist_comm u x] using hgap u hu
          · exact hC u hu v hv huv
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ⟨x, Finset.mem_insert_self .., by simpa using hδ⟩
        · obtain ⟨y, hy, hzy⟩ := hcov z hz
          exact ⟨y, Finset.mem_insert_of_mem hy, hzy⟩

theorem parallelDisk_nets (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ net : ℕ → Finset X, Monotone net ∧
      (∀ n, ∀ u ∈ net n, ∀ v ∈ net n, u ≠ v → parallelDisk_scale n ≤ dist u v) ∧
      ∀ n (x : X), ∃ y ∈ net n, dist x y < parallelDisk_scale n := by
  classical
  let sep (n : ℕ) (C : Finset X) :=
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → parallelDisk_scale n ≤ dist u v
  let cov (n : ℕ) (C : Finset X) :=
    ∀ x : X, ∃ y ∈ C, dist x y < parallelDisk_scale n
  have step (n : ℕ) (B : Finset X) :
      ∃ C : Finset X, sep n C ∧ cov n C ∧ (sep n B → B ⊆ C) := by
    by_cases h : sep n B
    · obtain ⟨C, hBC, hC, hc⟩ := parallelDisk_extend _ (parallelDisk_scale_pos n)
        Finset.univ B h
      exact ⟨C, hC, fun x => hc x (Finset.mem_univ _), fun _ => hBC⟩
    · obtain ⟨C, _, hC, hc⟩ := parallelDisk_extend _ (parallelDisk_scale_pos n)
        Finset.univ (∅ : Finset X) (by simp)
      exact ⟨C, hC, fun x => hc x (Finset.mem_univ _), fun h' => (h h').elim⟩
  choose grow hs hc he using step
  let net (n : ℕ) : Finset X := Nat.rec (grow 0 ∅) (fun i B => grow (i+1) B) n
  have hn (n : ℕ) : sep n (net n) ∧ cov n (net n) := by
    cases n with
    | zero => exact ⟨hs 0 ∅, hc 0 ∅⟩
    | succ i => exact ⟨hs (i+1) (net i), hc (i+1) (net i)⟩
  refine ⟨net, ?_, fun n => (hn n).1, fun n => (hn n).2⟩
  apply monotone_nat_of_le_succ
  intro n
  apply he (n+1) (net n)
  intro u hu v hv huv
  exact (parallelDisk_scale_anti (Nat.le_succ n)).trans ((hn n).1 u hu v hv huv)

theorem parallelDisk_scale_small (d : ℝ) (hd : 0 < d) :
    ∃ n, parallelDisk_scale n ≤ d := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / d)
  have hp (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      linarith [show 0 ≤ (k : ℝ) by positivity]
  refine ⟨n, (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^n)).2 ?_⟩
  have h := (div_lt_iff₀ hd).mp hn
  calc
    4 ≤ (n : ℝ) * d := h.le
    _ ≤ (2 : ℝ)^n * d := mul_le_mul_of_nonneg_right (by linarith [hp n]) hd.le
    _ = _ := mul_comm ..

theorem parallelDisk_birth (X : Type*) [MetricSpace X] [Fintype X] :
    ∃ j : X → ℕ,
      (∀ n (x : X), ∃ y, j y ≤ n ∧ dist x y < parallelDisk_scale n) ∧
      ∀ n (x y : X), j x ≤ n → j y ≤ n → x ≠ y →
        parallelDisk_scale n ≤ dist x y := by
  classical
  obtain ⟨net, hmono, hsep, hcov⟩ := parallelDisk_nets X
  have exhaust (x : X) : ∃ n, x ∈ net n := by
    have isolate (A : Finset X) :
        ∃ d : ℝ, 0 < d ∧ ∀ y ∈ A, y ≠ x → d ≤ dist x y := by
      induction A using Finset.induction_on with
      | empty => exact ⟨1, by norm_num, by simp⟩
      | insert z A hz ih =>
        obtain ⟨d, hd, h⟩ := ih
        by_cases he : z = x
        · subst z
          exact ⟨d, hd, fun y hy hyx => h y ((Finset.mem_insert.mp hy).resolve_left hyx) hyx⟩
        · refine ⟨min d (dist x z), lt_min hd (dist_pos.mpr (Ne.symm he)), ?_⟩
          intro y hy hyx
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact min_le_right .. 
          · exact (min_le_left ..).trans (h y hy hyx)
    obtain ⟨d, hd, hi⟩ := isolate Finset.univ
    obtain ⟨n, hn⟩ := parallelDisk_scale_small d hd
    obtain ⟨y, hy, hxy⟩ := hcov n x
    have he : y = x := by
      by_contra hne
      exact (not_lt_of_ge ((hi y (Finset.mem_univ _) hne).trans' hn)) hxy
    exact ⟨n, he ▸ hy⟩
  let j (x : X) := Nat.find (exhaust x)
  have hiff (x : X) (n : ℕ) : j x ≤ n ↔ x ∈ net n :=
    ⟨fun h => hmono h (Nat.find_spec (exhaust x)), fun h => Nat.find_min' (exhaust x) h⟩
  refine ⟨j, ?_, ?_⟩
  · intro n x
    obtain ⟨y, hy, hxy⟩ := hcov n x
    exact ⟨y, (hiff y n).2 hy, hxy⟩
  · intro n x y hx hy
    exact hsep n x ((hiff x n).1 hx) y ((hiff y n).1 hy)
```
