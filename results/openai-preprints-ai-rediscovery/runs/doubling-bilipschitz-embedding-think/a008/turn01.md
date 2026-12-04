```lean
theorem simultaneous_quadratic_barrier_chart
    {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (m n : ℕ) (hm : 4 ≤ m) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2 * h i) :
    ∃ F : Fin m → Fin (b^(m+4)+1) → S → ℝ,
      (∀ r c x y, |F r c x - F r c y| ≤ 3 * dist x y) ∧
      ∀ i < n, ∀ x y : S, h i ≤ dist x y → dist x y ≤ 2 * h i →
        (∃ g : S → ℝ,
          (∀ z, 0 ≤ g z ∧ g z ≤ h i) ∧
          (∀ u v, |g u - g v| ≤ (dist u v)^2 / h i) ∧
          16 * (h i / (2:ℝ)^m) ≤ g x ∧
          ∀ z, h i / 2 ≤ dist z x → g z = 0) →
        ∃ r c, h i / (2:ℝ)^m ≤ |F r c x - F r c y| := by
  classical
  let T : ℝ := 2^m
  have h16 : (16:ℝ) ≤ T := calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  have hT : 0 < T := by linarith
  let K := b^(m+4)
  let barrier (i : ℕ) (x : S) (g : S → ℝ) : Prop :=
    (∀ z, 0 ≤ g z ∧ g z ≤ h i) ∧
    (∀ u v, |g u - g v| ≤ (dist u v)^2 / h i) ∧
    16 * (h i / T) ≤ g x ∧ ∀ z, h i / 2 ≤ dist z x → g z = 0
  let good (i : ℕ) (x : S) : Prop := ∃ g, barrier i x g

  have net (s : ℝ) (hs : 0 < s) (A : Finset S) :
      ∃ N : Finset S, N ⊆ A ∧
        (∀ u ∈ N, ∀ v ∈ N, u ≠ v → s ≤ dist u v) ∧
        ∀ x ∈ A, ∃ u ∈ N, dist x u < s := by
    induction A using Finset.induction_on with
    | empty => exact ⟨∅, fun _ hx => hx, by simp, by simp⟩
    | @insert z A hz ih =>
      obtain ⟨N, hN, sep, cov⟩ := ih
      by_cases H : ∃ u ∈ N, dist z u < s
      · refine ⟨N, fun _ hu => Finset.mem_insert_of_mem (hN hu), sep, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact H
        · exact cov x hx
      · have far (u : S) (hu : u ∈ N) : s ≤ dist z u :=
          le_of_not_gt (fun e => H ⟨u, hu, e⟩)
        refine ⟨insert z N, ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact Finset.mem_insert_self ..
          · exact Finset.mem_insert_of_mem (hN hu)
        · intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | hu <;>
            rcases Finset.mem_insert.mp hv with rfl | hv
          · exact (huv rfl).elim
          · exact far _ hv
          · simpa only [dist_comm] using far _ hu
          · exact sep _ hu _ hv huv
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨_, Finset.mem_insert_self .., by simpa using hs⟩
          · obtain ⟨u, hu, hd⟩ := cov x hx
            exact ⟨u, Finset.mem_insert_of_mem hu, hd⟩

  have paint (N : Finset S) (R : ℝ)
      (cap : ∀ z : S, (N.filter fun u => dist u z < R).card ≤ K) :
      ∃ col : S → Fin (K+1), ∀ u ∈ N, ∀ v ∈ N,
        u ≠ v → col u = col v → R ≤ dist u v := by
    have aux (A : Finset S) (hA : A ⊆ N) :
        ∃ col : S → Fin (K+1), ∀ u ∈ A, ∀ v ∈ A,
          u ≠ v → col u = col v → R ≤ dist u v := by
      induction A using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, by simp⟩
      | @insert z A hz ih =>
        have sub : A ⊆ N := fun _ hu => hA (Finset.mem_insert_of_mem hu)
        obtain ⟨col, hcol⟩ := ih sub
        let B := A.filter fun u => dist u z < R
        let U := B.image col
        have count : U.card ≤ K := calc
          U.card ≤ B.card := Finset.card_image_le
          _ ≤ (N.filter fun u => dist u z < R).card := by
            apply Finset.card_le_card
            intro u hu
            obtain ⟨ha, hd⟩ := Finset.mem_filter.mp hu
            exact Finset.mem_filter.mpr ⟨sub ha, hd⟩
          _ ≤ K := cap z
        obtain ⟨k, hk⟩ : ∃ k : Fin (K+1), k ∉ U := by
          by_contra! all
          have H := Finset.card_le_card
            (show (Finset.univ : Finset (Fin (K+1))) ⊆ U from fun u _ => all u)
          simp only [Finset.card_univ, Fintype.card_fin] at H
          omega
        have far (v : S) (hv : v ∈ A) (he : k = col v) : R ≤ dist v z := by
          by_contra! hd
          exact hk (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩, he.symm⟩)
        refine ⟨fun u => if u = z then k else col u, ?_⟩
        intro u hu v hv huv he
        rcases Finset.mem_insert.mp hu with rfl | hu <;>
          rcases Finset.mem_insert.mp hv with rfl | hv
        · exact (huv rfl).elim
        · rw [dist_comm]
          exact far v hv (by simpa [Ne.symm huv] using he)
        · exact far u hu (by simpa [huv] using he.symm)
        · have eu : u ≠ z := fun e => hz (e ▸ hu)
          have ev : v ≠ z := fun e => hz (e ▸ hv)
          exact hcol u hu v hv huv (by simpa [eu, ev] using he)
    exact aux N (fun _ hu => hu)

  have envelope (A : Finset S) (g : S → S → ℝ) :
      ∃ G : S → ℝ, (∀ x, 0 ≤ G x) ∧
        (∀ u ∈ A, ∀ x, g u x ≤ G x) ∧
        ∀ x t, 0 ≤ t → (∀ u ∈ A, g u x ≤ t) → G x ≤ t := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => le_rfl, by simp, fun _ _ ht _ => ht⟩
    | @insert z A hz ih =>
      obtain ⟨G, G0, dom, least⟩ := ih
      refine ⟨fun x => max (g z x) (G x), fun x => (G0 x).trans (le_max_right ..), ?_, ?_⟩
      · intro u hu x
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_max_left .. 
        · exact (dom u hu x).trans (le_max_right ..)
      · intro x t ht H
        exact max_le (H z (Finset.mem_insert_self ..))
          (least x t ht (fun u hu => H u (Finset.mem_insert_of_mem hu)))

  have single (i : ℕ) :
      ∃ G : Fin (K+1) → S → ℝ,
        (∀ p x, 0 ≤ G p x ∧ G p x ≤ h i) ∧
        (∀ p x y, |G p x - G p y| ≤ (dist x y)^2 / h i) ∧
        ∀ x y, h i ≤ dist x y → dist x y ≤ 2*h i → good i x →
          ∃ p, 15*(h i/T) ≤ G p x - G p y := by
    let s := h i / T
    have hs : 0 < s := div_pos (hh i) hT
    have sT : s*T = h i := div_mul_cancel₀ _ hT.ne'
    have s4 : s ≤ h i / 4 := by
      nlinarith only [sT, mul_nonneg hs.le (show 0 ≤ T-4 by linarith)]
    let A := Finset.univ.filter (good i)
    obtain ⟨N, sub, sep, cov⟩ := net s hs A
    have cap (z : S) : (N.filter fun u => dist u z < 4*h i).card ≤ K := by
      let B := N.filter fun u => dist u z < 4*h i
      apply prism_pack_labels hb (fun u : S => u) (s/2) (by positivity) (m+4) z B
      · intro u hu
        have hd : dist u z < 4*h i := (Finset.mem_filter.mp hu).2
        have E : (2:ℝ)^(m+4)*(s/2) = 8*h i := by
          rw [pow_add]
          change T * 2^4 * (s/2) = 8*h i
          calc
            _ = 8*(s*T) := by ring
            _ = _ := by rw [sT]
        rw [E]
        linarith [hh i]
      · intro u hu v hv huv
        simpa only [show 2*(s/2) = s by ring] using
          sep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
    obtain ⟨col, clash⟩ := paint N (4*h i) cap
    let g (u : S) : S → ℝ := if H : good i u then Classical.choose H else fun _ => 0
    have spec (u : S) (hu : u ∈ N) : barrier i u (g u) := by
      have H : good i u := (Finset.mem_filter.mp (sub hu)).2
      simpa only [g, dif_pos H] using Classical.choose_spec H
    let B (p : Fin (K+1)) := N.filter fun u => col u = p
    have env (p : Fin (K+1)) := envelope (B p) g
    choose G G0 dom least using env
    have one (p : Fin (K+1)) (x y : S) :
        G p x ≤ G p y + (dist x y)^2 / h i := by
      apply least p x _ (add_nonneg (G0 p y) (by positivity))
      intro u hu
      have H := (abs_le.mp ((spec u (Finset.mem_filter.mp hu).1).2.1 x y)).2
      linarith only [H, dom p u hu y]
    refine ⟨G, ?_, ?_, ?_⟩
    · intro p x
      exact ⟨G0 p x, least p x _ (hh i).le
        (fun u hu => ((spec u (Finset.mem_filter.mp hu).1).1 x).2)⟩
    · intro p x y
      have H := one p y x
      rw [dist_comm y x] at H
      exact abs_le.mpr ⟨by linarith only [H], by linarith only [one p x y]⟩
    · intro x y hlo hhi hx
      obtain ⟨u, hu, hxu⟩ := cov x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      refine ⟨col u, ?_⟩
      have small : (dist u x)^2 / h i ≤ s := by
        rw [dist_comm u x]
        apply (div_le_iff₀ (hh i)).mpr
        calc
          _ ≤ s^2 := pow_le_pow_left₀ dist_nonneg hxu.le 2
          _ ≤ s*h i := by
            nlinarith only [mul_nonneg hs.le (show 0 ≤ h i - s by linarith [hh i])]
      have gx := (abs_le.mp (((spec u hu).2.1 u x).trans small)).2
      have gx' := dom (col u) u (Finset.mem_filter.mpr ⟨hu, rfl⟩) x
      have gy : G (col u) y ≤ 0 := by
        apply least _ _ _ le_rfl
        intro v hv
        obtain ⟨hvN, he⟩ := Finset.mem_filter.mp hv
        apply le_of_eq
        apply (spec v hvN).2.2.2
        by_cases e : v = u
        · subst v
          rw [dist_comm y u]
          linarith only [dist_triangle x u y, hlo, hxu, s4, hh i]
        · have H := clash u hu v hvN (Ne.symm e) he.symm
          have J := dist_triangle u x v
          rw [dist_comm u x] at J
          linarith only [J, dist_triangle x y v, H, hxu, s4, hhi, hh i]
      change 15*s ≤ _
      have high : 16*s ≤ g u u := (spec u hu).2.2.1
      linarith only [high, gx, gx', gy]

  choose G bounds smooth detect using single
  let L (r : Fin m) (c : Fin (K+1)) (j : ℕ) (x : S) :=
    if j % m = r.val then G j c x else 0
  have osc (r : Fin m) (c : Fin (K+1)) (j : ℕ) (x y : S) :
      |L r c j x - L r c j y| ≤ h j := by
    by_cases e : j % m = r.val
    · simp only [L, if_pos e]
      exact abs_le.mpr ⟨by linarith [(bounds j c y).2, (bounds j c x).1],
        by linarith [(bounds j c x).2, (bounds j c y).1]⟩
    · simpa [L, e] using (hh j).le
  have quad (r : Fin m) (c : Fin (K+1)) (j : ℕ) (x y : S) :
      |L r c j x - L r c j y| ≤ (dist x y)^2 / h j := by
    by_cases e : j % m = r.val
    · simpa only [L, if_pos e] using smooth j c x y
    · simpa [L, e] using (show 0 ≤ (dist x y)^2 / h j by positivity)
  let F (r : Fin m) (c : Fin (K+1)) (x : S) := ∑ j ∈ Finset.range n, L r c j x
  refine ⟨F, ?_, ?_⟩
  · intro r c
    exact route_dyadic_scalar_glue n h hh step (L r c)
      (fun j _ => osc r c j) (fun j _ => quad r c j)
  intro i hi x y hlo hhi hx
  obtain ⟨c, gain⟩ := detect i x y hlo hhi hx
  let r : Fin m := ⟨i % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨r, c, ?_⟩
  let W (k : ℕ) := ∑ j ∈ Finset.range k, (L r c j x - L r c j y)
  have ws (k : ℕ) : W (k+1) = W k + (L r c k x - L r c k y) := by
    simp only [W, Finset.sum_range_succ]
  have shift (j t : ℕ) : h (j+t) = (2:ℝ)^t * h j := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.add_succ, step, ih, pow_succ]; ring
  have mono : Monotone h := monotone_nat_of_le_succ fun j => by
    rw [step]
    linarith [hh j]
  have gap {j k : ℕ} (hlt : j < k) (he : j % m = k % m) : j+m ≤ k := by
    have A := Nat.mod_add_div j m
    have B := Nat.mod_add_div k m
    have H : j / m < k / m := by
      by_contra! hn
      have := Nat.mul_le_mul_left m hn
      omega
    have J := Nat.mul_le_mul_left m (show j/m+1 ≤ k/m from H)
    rw [Nat.mul_add, Nat.mul_one] at J
    omega
  let s := h i / T
  have hs : 0 < s := div_pos (hh i) hT
  have basic (k : ℕ) : |W k| ≤ h k := by
    induction k with
    | zero => simpa [W] using (hh 0).le
    | succ k ih =>
      rw [ws, step]
      exact (abs_add_le ..).trans (by linarith only [ih, osc r c k x y])
  have pre (k : ℕ) (hk : k ≤ i) : |W k| ≤ 2*s := by
    induction k with
    | zero => simpa [W] using (show 0 ≤ 2*s by positivity)
    | succ j ih =>
      by_cases e : j % m = r.val
      · have H := mono (gap (show j < i by omega) (show j % m = i % m from e))
        rw [shift j m] at H
        have J : h j ≤ s := (le_div_iff₀ hT).mpr (by simpa only [mul_comm] using H)
        exact (basic (j+1)).trans (by rw [step]; linarith only [J])
      · rw [ws, show L r c j x - L r c j y = 0 by simp [L, e], add_zero]
        exact ih (by omega)
  have tail (k t : ℕ) : |W (k+t) - W k| ≤ 2*(dist x y)^2 / h k := by
    induction t generalizing k with
    | zero =>
      simp only [Nat.add_zero, sub_self, abs_zero]
      positivity
    | succ t ih =>
      have E : W (k+(t+1)) - W k =
          (W ((k+1)+t) - W (k+1)) + (L r c k x - L r c k y) := by
        rw [show k+(t+1) = (k+1)+t by omega, ws k]
        ring
      rw [E]
      apply (abs_add_le ..).trans
      have A := ih (k+1)
      rw [step k, show 2*(dist x y)^2 / (2*h k) = (dist x y)^2 / h k by
        field_simp [(hh k).ne'] <;> ring] at A
      linarith only [A, quad r c k x y]
  have flat (t : ℕ) (ht : i+1+t ≤ i+m) : W (i+1+t) = W (i+1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      let j := i+1+t
      have ne : j % m ≠ r.val := by
        intro he
        have H := gap (show i < j by dsimp [j]; omega) (show i % m = j % m from he.symm)
        dsimp [j] at H
        omega
      change W (j+1) = _
      rw [ws, show L r c j x - L r c j y = 0 by simp [L, ne], add_zero]
      exact ih (by omega)
  have flat' (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ i+m) : W j = W (i+1) := by
    have E : i+1+(j-(i+1)) = j := by omega
    simpa only [E] using flat (j-(i+1)) (by omega)
  have post : |W n - W (i+1)| ≤ 8*s := by
    by_cases hn : n ≤ i+m
    · rw [flat' n (by omega) hn, sub_self, abs_zero]
      positivity
    · rw [← flat' (i+m) (by omega) le_rfl]
      have H := tail (i+m) (n-(i+m))
      rw [show i+m+(n-(i+m)) = n by omega, shift i m] at H
      apply H.trans
      change 2*(dist x y)^2 / (T*h i) ≤ 8*s
      apply (div_le_iff₀ (mul_pos hT (hh i))).mpr
      have E : 8*s*(T*h i) = 8*(h i)^2 := calc
        _ = 8*(s*T)*h i := by ring
        _ = _ := by rw [show s*T = h i from div_mul_cancel₀ _ hT.ne']; ring
      rw [E]
      nlinarith only [pow_le_pow_left₀ dist_nonneg hhi 2]
  have main := ws i
  simp only [L, r, if_pos rfl] at main
  change 15*s ≤ _ at gain
  have result : s ≤ |W n| := by
    linarith only [(abs_le.mp (pre i le_rfl)).1, (abs_le.mp post).1,
      main, gain, hs, le_abs_self (W n)]
  simpa only [W, F, Finset.sum_sub_distrib] using result
```
