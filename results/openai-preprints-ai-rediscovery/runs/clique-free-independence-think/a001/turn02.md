```lean
set_option maxHeartbeats 2000000 in
theorem cliqueFree_independent_set_entropy {V : Type} (G : SimpleGraph V)
    (r : ℕ) (hG : G.CliqueFree (r + 1)) (W : Finset V)
    (F : Finset (Finset V))
    (hF : ∀ s : Finset V, s ∈ F ↔
      s ⊆ W ∧ (s : Set V).Pairwise (fun x y => ¬ G.Adj x y)) :
    (F.card : ℝ) * (Real.log (F.card : ℝ) - 1) ≤
      (∑ s ∈ F, (s.card : ℝ)) * (r : ℝ) *
        Real.log (1 + Real.log (F.card : ℝ) / Real.log 2) := by
  classical
  have he : (∅ : Finset V) ∈ F :=
    (hF _).2 ⟨Finset.empty_subset _, by simp [Set.Pairwise]⟩
  have hFn : F.Nonempty := ⟨_, he⟩
  obtain ⟨A, hA, hmax⟩ :=
    Finset.exists_max_image F (fun s : Finset V => s.card) hFn

  let cap (R : V → V → Prop) (s : Finset V) (k : ℕ) : Prop :=
    ∀ C : Finset V, C ⊆ s → (C : Set V).Pairwise R → C.card ≠ k + 1
  let N : V → V → Prop := fun x y => ¬ G.Adj x y
  have swap {x y : V} (h : G.Adj x y) : G.Adj y x := by
    first
    | exact G.adj_symm h
    | exact h.symm
    | exact G.symm.symm _ _ h
  have restrictCap {R : V → V → Prop} {s t : Finset V} {k : ℕ}
      (h : cap R s k) (ht : t ⊆ s) : cap R t k := by
    intro C hc hp
    exact h C (hc.trans ht) hp
  have lowerCap {R : V → V → Prop} (hsym : ∀ {x y}, R x y → R y x)
      {s t : Finset V} {x : V} {k : ℕ} (hx : x ∈ s) (ht : t ⊆ s)
      (hxt : x ∉ t) (hR : ∀ y ∈ t, R x y) (h : cap R s (k + 1)) :
      cap R t k := by
    intro C hc hp hn
    apply h (insert x C)
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact ht (hc hy)
    · intro u hu v hv huv
      change u ∈ insert x C at hu
      change v ∈ insert x C at hv
      by_cases hux : u = x
      · have hvx : v ≠ x := fun e => huv (hux.trans e.symm)
        have hvC : v ∈ C := (Finset.mem_insert.mp hv).resolve_left hvx
        simpa only [hux] using hR v (hc hvC)
      · have huC : u ∈ C := (Finset.mem_insert.mp hu).resolve_left hux
        by_cases hvx : v = x
        · simpa only [hvx] using hsym (hR u (hc huC))
        · exact hp huC ((Finset.mem_insert.mp hv).resolve_left hvx) huv
    · have hxC : x ∉ C := fun h' => hxt (hc h')
      simp [hxC, hn]
  have zeroCap {R : V → V → Prop} {s : Finset V} (h : cap R s 0) :
      s.card = 0 := by
    by_contra hn
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    exact h {x} (Finset.singleton_subset_iff.mpr hx) (by simp [Set.Pairwise]) (by simp)
  have ram : ∀ i j (s : Finset V), cap G.Adj s i → cap N s j →
      s.card + 1 ≤ (j + 1)^i := by
    intro i
    induction i with
    | zero =>
      intro j s hc _
      simp [zeroCap hc]
    | succ i ih =>
      intro j
      induction j with
      | zero =>
        intro s _ hn
        simp [zeroCap hn]
      | succ j jh =>
        intro s hc hn
        by_cases hs : s = ∅
        · subst s
          simp only [Finset.card_empty, zero_add]
          exact Nat.succ_le_of_lt (by positivity)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        let t := (s.erase x).filter (G.Adj x)
        let u := (s.erase x).filter (fun y => ¬ G.Adj x y)
        have ht : t ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        have hu : u ⊆ s := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
        have hxt : x ∉ t := fun h =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hxu : x ∉ u := fun h =>
          (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        have hct : cap G.Adj t i :=
          lowerCap (R := G.Adj) (fun h => swap h) hx ht hxt
            (fun _ h => (Finset.mem_filter.mp h).2) hc
        have hnu : cap N u j :=
          lowerCap (R := N) (fun h h' => h (swap h')) hx hu hxu
            (fun _ h => (Finset.mem_filter.mp h).2) hn
        have bt := ih (j + 1) t hct (restrictCap hn ht)
        have bu := jh u (restrictCap hc hu) hnu
        have counts : t.card + u.card = (s.erase x).card := by
          have hd : Disjoint t u := by
            apply Finset.disjoint_left.mpr
            intro y hyt hyu
            exact (Finset.mem_filter.mp hyu).2 ((Finset.mem_filter.mp hyt).2)
          have hun : t ∪ u = s.erase x := by
            ext y
            simp only [t, u, Finset.mem_union, Finset.mem_filter]
            tauto
          rw [← Finset.card_union_of_disjoint hd, hun]
        rw [Finset.card_erase_of_mem hx] at counts
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨_, hx⟩
        calc
          s.card + 1 = (t.card + 1) + (u.card + 1) := by omega
          _ ≤ (j + 1 + 1)^i + (j + 1)^(i + 1) := Nat.add_le_add bt bu
          _ ≤ (j + 1 + 1)^i + (j + 1 + 1)^i * (j + 1) := by
            rw [pow_succ (j + 1) i]
            gcongr <;> omega
          _ = (j + 1 + 1)^(i + 1) := by rw [pow_succ]; ring
  have hcW : cap G.Adj W r := by
    intro C _ hp hn
    first
    | exact hG C ⟨hp, hn⟩
    | exact hG C ⟨hn, hp⟩
    | exact hG ⟨hp, hn⟩
  have hiW : cap N W A.card := by
    intro C hc hp hn
    have hle := hmax C ((hF C).2 ⟨hc, hp⟩)
    omega
  have hWr : (W.card : ℝ) + 1 ≤ ((A.card : ℝ) + 1)^r := by
    exact_mod_cast ram r A.card W hcW hiW

  have hsub : A.powerset ⊆ F := by
    intro s hs
    have h := Finset.mem_powerset.mp hs
    refine (hF s).2 ⟨h.trans ((hF A).1 hA).1, ?_⟩
    intro x hx y hy hxy
    exact ((hF A).1 hA).2 (h hx) (h hy) hxy
  have hpow : 2^A.card ≤ F.card := by simpa using Finset.card_le_card hsub
  have hpowR : (2 : ℝ)^A.card ≤ (F.card : ℝ) := by exact_mod_cast hpow
  have hAr : (A.card : ℝ) ≤ Real.log (F.card : ℝ) / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    simpa only [Real.log_pow] using
      Real.log_le_log (by positivity : 0 < (2 : ℝ)^A.card) hpowR
  let b : ℝ := (W.card : ℝ) + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hlog : Real.log b ≤
      (r : ℝ) * Real.log (1 + Real.log (F.card : ℝ) / Real.log 2) := by
    calc
      Real.log b ≤ Real.log (((A.card : ℝ) + 1)^r) := Real.log_le_log hb hWr
      _ = (r : ℝ) * Real.log ((A.card : ℝ) + 1) := by rw [Real.log_pow]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
        exact Real.log_le_log (by positivity) (by linarith)

  have hprod :
      (∏ i ∈ W, (1 + (fun _ : V => b⁻¹) i)) =
        ∑ t ∈ W.powerset, ∏ i ∈ t, (fun _ : V => b⁻¹) i := by
    first
    | apply Finset.prod_one_add
    | simpa only [add_comm] using (Finset.prod_add_one (fun _ : V => b⁻¹) W)
    | simpa only [add_comm] using (Finset.prod_add_one W (fun _ : V => b⁻¹))
    | simp_rw [add_comm (1 : ℝ)]; rw [Finset.prod_add]; simp
  have hwt : (∑ t ∈ F, (b⁻¹)^t.card) ≤ Real.exp 1 := by
    calc
      _ ≤ ∑ t ∈ W.powerset, (b⁻¹)^t.card :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht => Finset.mem_powerset.mpr ((hF t).1 ht).1)
          (fun _ _ _ => by positivity)
      _ = (1 + b⁻¹)^W.card := by simpa using hprod.symm
      _ ≤ (Real.exp (b⁻¹))^W.card := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [Real.add_one_le_exp (b⁻¹)]
      _ = Real.exp ((W.card : ℝ) * b⁻¹) := by rw [Real.exp_nat_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [← div_eq_mul_inv]
        apply (div_le_iff₀ hb).2
        dsimp [b]
        linarith
  let L : ℝ := Real.log (F.card : ℝ) - 1
  have hfpos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hFn
  have hL : Real.exp L * Real.exp 1 = (F.card : ℝ) := by
    rw [← Real.exp_add]
    simpa [L] using Real.exp_log hfpos
  have hwterm (s : Finset V) :
      Real.exp (L - (s.card : ℝ) * Real.log b) = Real.exp L * (b⁻¹)^s.card := by
    rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log hb, div_eq_mul_inv, inv_pow]
  have hs : ∑ s ∈ F, (1 + L - (s.card : ℝ) * Real.log b) ≤ (F.card : ℝ) := by
    calc
      _ ≤ ∑ s ∈ F, Real.exp (L - (s.card : ℝ) * Real.log b) := by
        apply Finset.sum_le_sum
        intro s _
        linarith [Real.add_one_le_exp (L - (s.card : ℝ) * Real.log b)]
      _ = Real.exp L * ∑ s ∈ F, (b⁻¹)^s.card := by
        simp_rw [hwterm]
        rw [Finset.mul_sum]
      _ ≤ Real.exp L * Real.exp 1 :=
        mul_le_mul_of_nonneg_left hwt (Real.exp_pos _).le
      _ = _ := hL
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  calc
    (F.card : ℝ) * (Real.log (F.card : ℝ) - 1) ≤
        (∑ s ∈ F, (s.card : ℝ)) * Real.log b := by
      change (F.card : ℝ) * L ≤ _
      linarith
    _ ≤ (∑ s ∈ F, (s.card : ℝ)) *
        ((r : ℝ) * Real.log (1 + Real.log (F.card : ℝ) / Real.log 2)) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring
```
