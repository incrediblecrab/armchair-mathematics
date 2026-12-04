```lean
section
set_option maxHeartbeats 4000000

private theorem qb_net {X : Type*} [PseudoMetricSpace X]
    (s : ℝ) (hs : 0 < s) (A : Finset X) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ u ∈ N, ∀ v ∈ N, u ≠ v → s ≤ dist u v) ∧
      ∀ x ∈ A, ∃ u ∈ N, dist x u < s := by
  classical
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
    · have far (u : X) (hu : u ∈ N) : s ≤ dist z u :=
        le_of_not_gt (fun e => H ⟨u, hu, e⟩)
      refine ⟨insert z N, ?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.mem_insert_self ..
        · exact Finset.mem_insert_of_mem (hN hu)
      · intro u hu v hv huv
        by_cases eu : u = z
        · subst u
          exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
        by_cases ev : v = z
        · subst v
          rw [dist_comm]
          exact far u ((Finset.mem_insert.mp hu).resolve_left eu)
        exact sep u ((Finset.mem_insert.mp hu).resolve_left eu)
          v ((Finset.mem_insert.mp hv).resolve_left ev) huv
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨_, Finset.mem_insert_self .., by simpa using hs⟩
        · obtain ⟨u, hu, hd⟩ := cov x hx
          exact ⟨u, Finset.mem_insert_of_mem hu, hd⟩

private theorem qb_color {X : Type*} [PseudoMetricSpace X]
    (N : Finset X) (K : ℕ) (R : ℝ)
    (cap : ∀ z : X, (N.filter fun u => dist u z < R).card ≤ K) :
    ∃ col : X → Fin (K+1), ∀ u ∈ N, ∀ v ∈ N,
      u ≠ v → col u = col v → R ≤ dist u v := by
  classical
  have aux (A : Finset X) (hA : A ⊆ N) :
      ∃ col : X → Fin (K+1), ∀ u ∈ A, ∀ v ∈ A,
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
      have far (v : X) (hv : v ∈ A) (he : k = col v) : R ≤ dist v z := by
        by_contra! hd
        exact hk (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hd⟩, he.symm⟩)
      refine ⟨fun u => if u = z then k else col u, ?_⟩
      intro u hu v hv huv he
      by_cases eu : u = z
      · subst u
        rw [dist_comm]
        exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
          (by simpa [huv.symm] using he)
      by_cases ev : v = z
      · subst v
        exact far u ((Finset.mem_insert.mp hu).resolve_left eu)
          (by simpa [eu] using he.symm)
      exact hcol u ((Finset.mem_insert.mp hu).resolve_left eu)
        v ((Finset.mem_insert.mp hv).resolve_left ev) huv (by simpa [eu, ev] using he)
  exact aux N (fun _ hu => hu)

private theorem qb_envelope {X : Type*} (A : Finset X) (g : X → X → ℝ) :
    ∃ G : X → ℝ, (∀ x, 0 ≤ G x) ∧
      (∀ u ∈ A, ∀ x, g u x ≤ G x) ∧
      ∀ x t, 0 ≤ t → (∀ u ∈ A, g u x ≤ t) → G x ≤ t := by
  classical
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

private def qbBarrier {X : Type*} [PseudoMetricSpace X]
    (H s : ℝ) (x : X) (g : X → ℝ) : Prop :=
  (∀ z, 0 ≤ g z ∧ g z ≤ H) ∧
  (∀ u v, |g u - g v| ≤ (dist u v)^2 / H) ∧
  16*s ≤ g x ∧ ∀ z, H/2 ≤ dist z x → g z = 0

private theorem qb_level {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (k : ℕ) (H s : ℝ)
    (hH : 0 < H) (hs : 0 < s) (hs4 : s ≤ H/4)
    (hpack : 4*H ≤ (2:ℝ)^k*(s/2)) :
    ∃ G : Fin (b^k+1) → S → ℝ,
      (∀ c x, 0 ≤ G c x ∧ G c x ≤ H) ∧
      (∀ c x y, |G c x - G c y| ≤ (dist x y)^2 / H) ∧
      ∀ x y, H ≤ dist x y → dist x y ≤ 2*H →
        (∃ g, qbBarrier H s x g) → ∃ c, 15*s ≤ G c x - G c y := by
  classical
  let good (x : S) : Prop := ∃ g, qbBarrier H s x g
  let A := Finset.univ.filter good
  obtain ⟨N, sub, sep, cov⟩ := qb_net s hs A
  have cap (z : S) : (N.filter fun u => dist u z < 4*H).card ≤ b^k := by
    let B := N.filter fun u => dist u z < 4*H
    apply prism_pack_labels hb (fun u : S => u) (s/2) (by positivity) k z B
    · intro u hu
      exact lt_of_lt_of_le (show dist u z < 4*H from (Finset.mem_filter.mp hu).2) hpack
    · intro u hu v hv huv
      rw [show 2*(s/2) = s by ring]
      exact sep u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv
  obtain ⟨col, clash⟩ := qb_color N (b^k) (4*H) cap
  let g (u : S) : S → ℝ := if h : good u then Classical.choose h else fun _ => 0
  have spec (u : S) (hu : u ∈ N) : qbBarrier H s u (g u) := by
    have hg : good u := (Finset.mem_filter.mp (sub hu)).2
    simpa only [g, dif_pos hg] using Classical.choose_spec hg
  let B (c : Fin (b^k+1)) := N.filter fun u => col u = c
  have env (c : Fin (b^k+1)) := qb_envelope (B c) g
  choose G G0 dom least using env
  have one (c : Fin (b^k+1)) (x y : S) :
      G c x ≤ G c y + (dist x y)^2 / H := by
    apply least c x _ (add_nonneg (G0 c y) (by positivity))
    intro u hu
    have J := (abs_le.mp ((spec u (Finset.mem_filter.mp hu).1).2.1 x y)).2
    linarith only [J, dom c u hu y]
  refine ⟨G, ?_, ?_, ?_⟩
  · intro c x
    exact ⟨G0 c x, least c x H hH.le
      (fun u hu => ((spec u (Finset.mem_filter.mp hu).1).1 x).2)⟩
  · intro c x y
    have J := one c y x
    rw [dist_comm y x] at J
    exact abs_le.mpr ⟨by linarith only [J], by linarith only [one c x y]⟩
  · intro x y hlo hhi hx
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    obtain ⟨u, hu, hxu⟩ := cov x hxA
    refine ⟨col u, ?_⟩
    have small : (dist u x)^2 / H ≤ s := by
      rw [dist_comm u x]
      apply (div_le_iff₀ hH).mpr
      calc
        _ ≤ s^2 := pow_le_pow_left₀ dist_nonneg hxu.le 2
        _ ≤ s*H := by nlinarith only [mul_nonneg hs.le (show 0 ≤ H-s by linarith)]
    have gx := (abs_le.mp (((spec u hu).2.1 u x).trans small)).2
    have gx' := dom (col u) u (Finset.mem_filter.mpr ⟨hu, rfl⟩) x
    have gy : G (col u) y ≤ 0 := by
      apply least _ _ _ le_rfl
      intro v hv
      have hvN : v ∈ N := (Finset.mem_filter.mp hv).1
      have he : col v = col u := (Finset.mem_filter.mp hv).2
      apply le_of_eq
      apply (spec v hvN).2.2.2
      by_cases e : v = u
      · subst v
        rw [dist_comm y u]
        linarith only [dist_triangle x u y, hlo, hxu, hs4, hH]
      · have J := clash u hu v hvN (Ne.symm e) he.symm
        have J' := dist_triangle u x v
        rw [dist_comm u x] at J'
        linarith only [J, J', dist_triangle x y v, hxu, hs4, hhi, hH]
    linarith only [(spec u hu).2.2.1, gx, gx', gy]

private theorem qb_kept_sum (m n i : ℕ) (hm : 4 ≤ m) (hi : i < n)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (step : ∀ j, h (j+1) = 2*h j)
    (d : ℝ) (hd : 0 ≤ d) (hd2 : d ≤ 2*h i) (u : ℕ → ℝ)
    (osc : ∀ j, |u j| ≤ h j) (quad : ∀ j, |u j| ≤ d^2 / h j)
    (off : ∀ j, j % m ≠ i % m → u j = 0)
    (gain : 15*(h i / (2:ℝ)^m) ≤ u i) :
    h i / (2:ℝ)^m ≤ |∑ j ∈ Finset.range n, u j| := by
  let T : ℝ := 2^m
  have hT : 0 < T := by dsimp [T]; positivity
  let s := h i / T
  have hs : 0 < s := div_pos (hh i) hT
  let W (k : ℕ) := ∑ j ∈ Finset.range k, u j
  have ws (k : ℕ) : W (k+1) = W k + u k := Finset.sum_range_succ ..
  have shift (j t : ℕ) : h (j+t) = (2:ℝ)^t * h j := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.add_succ, step, ih, pow_succ]; ring
  have mono : Monotone h := monotone_nat_of_le_succ fun j => by
    rw [step j]
    linarith only [hh j]
  have gap {j k : ℕ} (hlt : j < k) (he : j % m = k % m) : j+m ≤ k := by
    have A := Nat.mod_add_div j m
    have B := Nat.mod_add_div k m
    have H : j / m < k / m := by
      by_contra! hn
      have J := Nat.mul_le_mul_left m hn
      omega
    have J := Nat.mul_le_mul_left m (show j/m+1 ≤ k/m from H)
    rw [Nat.mul_add, Nat.mul_one] at J
    omega
  have basic (k : ℕ) : |W k| ≤ h k := by
    induction k with
    | zero => simpa [W] using (hh 0).le
    | succ k ih =>
      rw [ws, step k]
      exact (abs_add_le ..).trans (by linarith only [ih, osc k])
  have pre (k : ℕ) (hk : k ≤ i) : |W k| ≤ 2*s := by
    induction k with
    | zero => simpa [W] using (show 0 ≤ 2*s by positivity)
    | succ j ih =>
      by_cases e : j % m = i % m
      · have H := mono (gap (show j < i by omega) e)
        rw [shift j m] at H
        have J : h j ≤ s := (le_div_iff₀ hT).mpr (by
          change h j * (2:ℝ)^m ≤ h i
          rw [mul_comm]
          exact H)
        exact (basic (j+1)).trans (by rw [step j]; linarith only [J])
      · rw [ws, off j e, add_zero]
        exact ih (by omega)
  have tail (k t : ℕ) : |W (k+t) - W k| ≤ 2*d^2 / h k := by
    induction t generalizing k with
    | zero =>
      have hk := hh k
      simp only [Nat.add_zero, sub_self, abs_zero]
      positivity
    | succ t ih =>
      have E : W (k+(t+1)) - W k = (W ((k+1)+t) - W (k+1)) + u k := by
        rw [show k+(t+1) = (k+1)+t by omega, ws k]
        ring
      rw [E]
      apply (abs_add_le ..).trans
      have A := ih (k+1)
      rw [step k, show 2*d^2 / (2*h k) = d^2 / h k by
        field_simp [(hh k).ne'] <;> ring] at A
      calc
        _ ≤ d^2 / h k + d^2 / h k := add_le_add A (quad k)
        _ = 2*d^2 / h k := by ring
  have flat (t : ℕ) (ht : i+1+t ≤ i+m) : W (i+1+t) = W (i+1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have ne : (i+1+t) % m ≠ i % m := by
        intro he
        have H := gap (show i < i+1+t by omega) he.symm
        omega
      change W ((i+1+t)+1) = _
      rw [ws, off _ ne, add_zero]
      exact ih (by omega)
  have flat' (j : ℕ) (hj : i+1 ≤ j) (hj' : j ≤ i+m) : W j = W (i+1) := by
    have E : i+1+(j-(i+1)) = j := by omega
    simpa only [E] using flat (j-(i+1)) (by omega)
  have post : |W n - W (i+1)| ≤ 8*s := by
    by_cases hn : n ≤ i+m
    · rw [flat' n (by omega) hn, sub_self, abs_zero]
      positivity
    · rw [← flat' (i+m) (by omega) le_rfl]
      have J := tail (i+m) (n-(i+m))
      rw [show i+m+(n-(i+m)) = n by omega, shift i m] at J
      apply J.trans
      change 2*d^2 / (T*h i) ≤ 8*s
      apply (div_le_iff₀ (mul_pos hT (hh i))).mpr
      have E : 8*s*(T*h i) = 8*(h i)^2 := calc
        _ = 8*(s*T)*h i := by ring
        _ = _ := by rw [show s*T = h i from div_mul_cancel₀ _ hT.ne']; ring
      rw [E]
      nlinarith only [pow_le_pow_left₀ hd hd2 2]
  change 15*s ≤ u i at gain
  change s ≤ |W n|
  linarith only [(abs_le.mp (pre i le_rfl)).1, (abs_le.mp post).1,
    ws i, gain, hs, le_abs_self (W n)]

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
  have Q (i : ℕ) : 0 < h i / T := div_pos (hh i) hT
  have Qmul (i : ℕ) : (h i / T)*T = h i := div_mul_cancel₀ _ hT.ne'
  have Q4 (i : ℕ) : h i / T ≤ h i / 4 := by
    nlinarith only [Qmul i, mul_nonneg (Q i).le (show 0 ≤ T-4 by linarith)]
  have Qpack (i : ℕ) : 4*h i ≤ (2:ℝ)^(m+4)*((h i / T)/2) := by
    rw [pow_add]
    change 4*h i ≤ T * 2^4 * ((h i / T)/2)
    calc
      _ ≤ 8*h i := by linarith only [hh i]
      _ = 8*((h i / T)*T) := by rw [Qmul]
      _ = _ := by ring
  have lev (i : ℕ) := qb_level hb (m+4) (h i) (h i/T) (hh i) (Q i) (Q4 i) (Qpack i)
  choose G bounds smooth detect using lev
  let L (r : Fin m) (c : Fin (b^(m+4)+1)) (j : ℕ) (x : S) :=
    if j % m = r.val then G j c x else 0
  have osc (r : Fin m) (c : Fin (b^(m+4)+1)) (j : ℕ) (x y : S) :
      |L r c j x - L r c j y| ≤ h j := by
    by_cases e : j % m = r.val
    · simp only [L, if_pos e]
      exact abs_le.mpr ⟨by linarith only [(bounds j c y).2, (bounds j c x).1],
        by linarith only [(bounds j c x).2, (bounds j c y).1]⟩
    · simpa [L, e] using (hh j).le
  have quad (r : Fin m) (c : Fin (b^(m+4)+1)) (j : ℕ) (x y : S) :
      |L r c j x - L r c j y| ≤ (dist x y)^2 / h j := by
    by_cases e : j % m = r.val
    · simpa only [L, if_pos e] using smooth j c x y
    · have hj := hh j
      simpa [L, e] using (show 0 ≤ (dist x y)^2 / h j by positivity)
  let F (r : Fin m) (c : Fin (b^(m+4)+1)) (x : S) := ∑ j ∈ Finset.range n, L r c j x
  refine ⟨F, ?_, ?_⟩
  · intro r c
    exact route_dyadic_scalar_glue n h hh step (L r c)
      (fun j _ => osc r c j) (fun j _ => quad r c j)
  intro i hi x y hlo hhi hx
  obtain ⟨c, gain⟩ := detect i x y hlo hhi hx
  let r : Fin m := ⟨i % m, Nat.mod_lt _ (by omega)⟩
  refine ⟨r, c, ?_⟩
  have J := qb_kept_sum m n i hm hi h hh step (dist x y) dist_nonneg hhi
    (fun j => L r c j x - L r c j y) (fun j => osc r c j x y) (fun j => quad r c j x y)
    (by intro j e; simp [L, r, e]) (by simpa [L, r] using gain)
  simpa only [F, Finset.sum_sub_distrib] using J

private theorem qb_potential {X : Type*} [PseudoMetricSpace X]
    (H s : ℝ) (hH : 0 < H) (hcap : 16*s ≤ H) (x : X)
    (hexit : ∀ (k : ℕ) (p : ℕ → X), p 0 = x → H/2 ≤ dist (p k) x →
      16*s ≤ ∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H) :
    ∃ g : X → ℝ, qbBarrier H s x g := by
  classical
  let work (k : ℕ) (p : ℕ → X) :=
    ∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H
  let C (u : X) : Set ℝ := {t | t = H ∨ ∃ (k : ℕ) (p : ℕ → X),
    p 0 = u ∧ H/2 ≤ dist (p k) x ∧ t = work k p}
  have cap (u : X) : H ∈ C u := Or.inl rfl
  have non (u : X) : (C u).Nonempty := ⟨H, cap u⟩
  have low (u : X) (t : ℝ) (ht : t ∈ C u) : 0 ≤ t := by
    rcases ht with e | ⟨k, p, _, _, e⟩
    · rw [e]; exact hH.le
    · rw [e]
      exact Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) hH.le
  have bd (u : X) : BddBelow (C u) := ⟨0, fun t ht => low u t ht⟩
  let g (u : X) := sInf (C u)
  have top (u : X) : g u ≤ H := csInf_le (bd u) (cap u)
  have bot (u : X) : 0 ≤ g u := le_csInf (non u) (low u)
  have one (u v : X) : g u ≤ g v + dist u v ^ 2 / H := by
    have A : g u - dist u v ^ 2 / H ≤ g v := by
      apply le_csInf (non v)
      intro t ht
      rcases ht with e | ⟨k, p, hp, he, hc⟩
      · rw [e]
        linarith only [top u, div_nonneg (sq_nonneg (dist u v)) hH.le]
      · let w : ℕ → X := fun j => Nat.casesOn j u p
        have we : work (k+1) w = work k p + dist u v ^ 2 / H := by
          unfold work
          rw [Finset.sum_range_succ']
          first
          | change (∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H) +
                dist u (p 0)^2/H = _
            rw [hp]
          | change dist u (p 0)^2/H +
                (∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / H) = _
            rw [hp, add_comm]
        have mem : t + dist u v ^ 2 / H ∈ C u := by
          refine Or.inr ⟨k+1, w, rfl, ?_, ?_⟩
          · exact he
          · rw [we, hc]
        have J : g u ≤ t + dist u v ^ 2 / H := csInf_le (bd u) mem
        linarith only [J]
    linarith only [A]
  refine ⟨g, fun u => ⟨bot u, top u⟩, ?_, ?_, ?_⟩
  · intro u v
    have J := one v u
    rw [dist_comm v u] at J
    exact abs_le.mpr ⟨by linarith only [J], by linarith only [one u v]⟩
  · apply le_csInf (non x)
    intro t ht
    rcases ht with e | ⟨k, p, hp, he, hc⟩
    · rw [e]; exact hcap
    · rw [hc]; exact hexit k p hp he
  · intro z hz
    have mem : (0 : ℝ) ∈ C z :=
      Or.inr ⟨0, fun _ => z, rfl, hz, by simp [work]⟩
    exact le_antisymm (csInf_le (bd z) mem) (bot z)

theorem simultaneous_cheap_chain_alternative
    {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (m n : ℕ) (hm : 4 ≤ m) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2 * h i) :
    ∃ F : Fin m → Fin (b^(m+4)+1) → S → ℝ,
      (∀ r c x y, |F r c x - F r c y| ≤ 3 * dist x y) ∧
      ∀ i < n, ∀ x y : S, h i ≤ dist x y → dist x y ≤ 2 * h i →
        (∃ r c, h i / (2:ℝ)^m ≤ |F r c x - F r c y|) ∨
        ∀ z : S, z = x ∨ z = y →
          ∃ (k : ℕ) (p : ℕ → S), p 0 = z ∧ h i / 2 ≤ dist (p k) z ∧
            (∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / h i) <
              16 * (h i / (2:ℝ)^m) := by
  classical
  obtain ⟨F, hF, detect⟩ := simultaneous_quadratic_barrier_chart hb m n hm h hh step
  refine ⟨F, hF, ?_⟩
  intro i hi x y hlo hhi
  by_cases hit : ∃ r c, h i / (2:ℝ)^m ≤ |F r c x - F r c y|
  · exact Or.inl hit
  apply Or.inr
  intro z hz
  by_contra hn
  have H (k : ℕ) (p : ℕ → S) (hp : p 0 = z) (he : h i / 2 ≤ dist (p k) z) :
      16 * (h i / (2:ℝ)^m) ≤ ∑ j ∈ Finset.range k, (dist (p j) (p (j+1)))^2 / h i :=
    le_of_not_gt (fun hl => hn ⟨k, p, hp, he, hl⟩)
  have ht : 0 < (2:ℝ)^m := by positivity
  have h16 : (16:ℝ) ≤ 2^m := calc
    (16:ℝ) = 2^4 := by norm_num
    _ ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hm
  have hcap : 16 * (h i / (2:ℝ)^m) ≤ h i := calc
    _ ≤ (2:ℝ)^m * (h i / (2:ℝ)^m) :=
      mul_le_mul_of_nonneg_right h16 (div_pos (hh i) ht).le
    _ = h i := by rw [mul_comm, div_mul_cancel₀ _ ht.ne']
  have Z := qb_potential (h i) (h i / (2:ℝ)^m) (hh i) hcap z H
  apply hit
  rcases hz with ex | ey
  · rw [ex] at Z
    exact detect i hi x y hlo hhi Z
  · rw [ey] at Z
    have lo : h i ≤ dist y x := by rwa [dist_comm y x]
    have up : dist y x ≤ 2 * h i := by rwa [dist_comm y x]
    obtain ⟨r, c, hc⟩ := detect i hi y x lo up Z
    exact ⟨r, c, by simpa only [abs_sub_comm (F r c y) (F r c x)] using hc⟩

end
```
