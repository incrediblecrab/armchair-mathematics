```lean
namespace DemandCycleLength

private theorem makeNet {X : Type*} [PseudoMetricSpace X]
    (A : Finset X) (r : ℝ) (hr : 0 < r) :
    ∃ N : Finset X,
      (∀ a ∈ N, ∀ b ∈ N, a ≠ b → r ≤ dist a b) ∧
      ∀ a ∈ A, ∃ c ∈ N, dist a c < r := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨N, sep, cover⟩ := ih
    by_cases H : ∃ c ∈ N, dist x c < r
    · refine ⟨N, sep, ?_⟩
      intro a ha
      rcases Finset.mem_insert.mp ha with e | h
      · subst a
        exact H
      · exact cover a h
    · have far (c : X) (hc : c ∈ N) : r ≤ dist x c :=
        le_of_not_gt (fun h => H ⟨c, hc, h⟩)
      refine ⟨insert x N, ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with ea | ha <;>
          rcases Finset.mem_insert.mp hb with eb | hb
        · exact (hab (ea.trans eb.symm)).elim
        · simpa only [ea] using far b hb
        · rw [eb, dist_comm]
          exact far a ha
        · exact sep a ha b hb hab
      · intro a ha
        rcases Finset.mem_insert.mp ha with ea | ha
        · subst a
          exact ⟨x, Finset.mem_insert_self .., by simpa using hr⟩
        · obtain ⟨c, hc, hd⟩ := cover a ha
          exact ⟨c, Finset.mem_insert_of_mem hc, hd⟩

private theorem paint {X : Type*} (R : X → X → Prop)
    (sym : ∀ a b, R a b → R b a) (K : ℕ) (N : Finset X) :
    (∀ x ∈ N, ∀ B : Finset X, B ⊆ N → (∀ y ∈ B, R x y) → B.card ≤ K) →
    ∃ f : X → Fin (K+1), ∀ a ∈ N, ∀ b ∈ N, a ≠ b → R a b → f a ≠ f b := by
  classical
  induction N using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, by simp⟩
  | insert x N hx ih =>
    intro loc
    have lift {z : X} (hz : z ∈ N) : z ∈ insert x N := Finset.mem_insert_of_mem hz
    obtain ⟨f, hf⟩ := ih (fun z hz B hB hR =>
      loc z (lift hz) B (fun y hy => lift (hB hy)) hR)
    let B := N.filter (R x)
    have hB : B.card ≤ K := loc x (Finset.mem_insert_self ..) B
      (fun y hy => lift (Finset.mem_filter.mp hy).1)
      (fun y hy => (Finset.mem_filter.mp hy).2)
    have hm : ∃ t : Fin (K+1), t ∉ B.image f := by
      by_contra! hall
      have sub : (Finset.univ : Finset (Fin (K+1))) ⊆ B.image f := fun t _ => hall t
      have A := Finset.card_le_card sub
      have C : (B.image f).card ≤ B.card := Finset.card_image_le
      simp only [Finset.card_univ, Fintype.card_fin] at A
      omega
    obtain ⟨t, ht⟩ := hm
    have edge (y : X) (hy : y ∈ N) (hR : R x y) : t ≠ f y := by
      intro he
      apply ht
      rw [he]
      exact Finset.mem_image_of_mem f (show y ∈ B from Finset.mem_filter.mpr ⟨hy, hR⟩)
    refine ⟨fun z => if z = x then t else f z, ?_⟩
    intro a ha b hb hab hR
    rcases Finset.mem_insert.mp ha with ea | ha
    · subst a
      have hb' := (Finset.mem_insert.mp hb).resolve_left hab.symm
      simpa [hab.symm] using edge b hb' hR
    rcases Finset.mem_insert.mp hb with eb | hb
    · subst b
      simpa [hab] using (edge a ha (sym a x hR)).symm
    · have ea : a ≠ x := fun e => hx (e ▸ ha)
      have eb : b ≠ x := fun e => hx (e ▸ hb)
      simpa [ea, eb] using hf a ha b hb hab hR

private theorem band {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {I : Type*} (p q : I → S) (A : Finset I) (h : ℝ) (hh : 0 < h)
    (size : ∀ i ∈ A, h ≤ dist (p i) (q i) ∧ dist (p i) (q i) ≤ 2*h) :
    ∃ G : Fin (b^6+1) → S → ℝ,
      (∀ t x y, G t x - G t y ≤ dist x y) ∧
      ∀ i ∈ A, ∃ t, h/2 ≤ G t (q i) - G t (p i) := by
  classical
  obtain ⟨N, sep, cover⟩ := makeNet (A.image p) (h/8) (by positivity)
  obtain ⟨col, proper⟩ := paint (fun x y : S => dist y x < 4*h)
    (fun x y e => by simpa only [dist_comm x y] using e) (b^6) N (by
      intro x _ B hB hclose
      apply prism_pack_labels hb (fun z : S => z) (h/16) (by positivity) 6 x B
      · intro y hy
        have H := hclose y hy
        change dist y x < 4*h at H
        change dist y x < (2:ℝ)^6*(h/16)
        linarith
      · intro y hy z hz hne
        have H := sep y (hB hy) z (hB hz) hne
        change 2*(h/16) ≤ dist y z
        linarith)
  let V (t : Fin (b^6+1)) (z : S) : Set ℝ :=
    {v | v = h ∨ ∃ c ∈ N, col c = t ∧ v = dist z c}
  let G (t : Fin (b^6+1)) (z : S) := sInf (V t z)
  have ne (t) (z) : (V t z).Nonempty := ⟨h, Or.inl rfl⟩
  have bd (t) (z) : BddBelow (V t z) := by
    refine ⟨0, ?_⟩
    rintro v (rfl | ⟨c, _, _, rfl⟩)
    · exact hh.le
    · exact dist_nonneg
  have cap (t) (z) : G t z ≤ h := csInf_le (bd t z) (Or.inl rfl)
  have ub (t) (z c : S) (hc : c ∈ N) (he : col c = t) :
      G t z ≤ dist z c := csInf_le (bd t z) (Or.inr ⟨c, hc, he, rfl⟩)
  refine ⟨G, ?_, ?_⟩
  · intro t x y
    have H : G t x - dist x y ≤ G t y := by
      apply le_csInf (ne t y)
      rintro v (rfl | ⟨c, hc, he, rfl⟩)
      · linarith only [cap t x, show 0 ≤ dist x y from dist_nonneg]
      · linarith only [ub t x c hc he, dist_triangle x y c]
    linarith
  · intro i hi
    obtain ⟨c, hc, hd⟩ := cover (p i) (Finset.mem_image_of_mem p hi)
    have low := ub (col c) (p i) c hc rfl
    have high : 3*h/4 ≤ G (col c) (q i) := by
      apply le_csInf (ne (col c) (q i))
      rintro v (rfl | ⟨z, hz, he, rfl⟩)
      · linarith
      · by_cases eq : z = c
        · subst z
          have T := dist_triangle (p i) c (q i)
          rw [dist_comm c (q i)] at T
          linarith only [T, (size i hi).1, hd, hh]
        · have far : 4*h ≤ dist c z := by
            by_contra! hh'
            exact proper z hz c hc eq hh' he
          have T := dist_triangle c (p i) z
          rw [dist_comm c (p i)] at T
          linarith only [T, dist_triangle (p i) (q i) z, (size i hi).2, hd, far, hh]
    exact ⟨col c, by linarith only [hd, low, high, hh]⟩

private theorem level_gap {a b m : ℕ} (h : a < b) (e : a % m = b % m) :
    a + m ≤ b := by
  have A := Nat.mod_add_div a m
  have B := Nat.mod_add_div b m
  have Q : a / m < b / m := by
    by_contra! hh
    have T := Nat.mul_le_mul_left m hh
    omega
  have T := Nat.mul_le_mul_left m (show a / m + 1 ≤ b / m from Q)
  rw [Nat.mul_add, Nat.mul_one] at T
  omega

-- To obstruct this palette at threshold d/8, a demand cycle needs
-- more than 2^m / 12 edges. Repetitions and arbitrary endpoint order
-- are allowed; the bound even holds for a union of monochromatic cycles.
theorem short_cycle_palette {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    {I : Type*} [Fintype I] (p q : I → S) (r : ℝ) (hr : 0 < r)
    (level : I → ℕ)
    (size : ∀ i, (2:ℝ)^(level i)*r ≤ dist (p i) (q i) ∧
      dist (p i) (q i) ≤ 2*((2:ℝ)^(level i)*r))
    (m : ℕ) (hm : 0 < m) :
    ∃ col : I → Fin (b^6+1) × Fin m,
      ∀ (n : ℕ) (v : Fin n → I) (u : Fin n) (π : Equiv.Perm (Fin n)),
        12*n ≤ 2^m →
        (∀ j, col (v j) = col (v u) ∧ level (v j) ≤ level (v u)) →
        (∑ j, dist (p (v j)) (q (v j))) ≤
          8 * ∑ j, dist (q (v j)) (p (v (π j))) := by
  classical
  let H (s : ℕ) := (2:ℝ)^s*r
  have pos (s) : 0 < H s := by dsimp [H]; positivity
  let A (s : ℕ) := Finset.univ.filter (fun i : I => level i = s)
  have B (s : ℕ) := band hb p q (A s) (H s) (pos s) (by
    intro i hi
    have e : level i = s := (Finset.mem_filter.mp hi).2
    simpa only [H, e] using size i)
  choose G lip hits using B
  have hit (i : I) := hits (level i) i (by simp [A])
  choose label good using hit
  let col (i : I) : Fin (b^6+1) × Fin m := (label i, ⟨level i % m, Nat.mod_lt _ hm⟩)
  refine ⟨col, ?_⟩
  intro n v u π hn same
  let s := level (v u)
  let t := label (v u)
  let g := G s t
  let d (j : Fin n) := dist (p (v j)) (q (v j))
  let e := H s / (2:ℝ)^m
  have hp : 0 < (2:ℝ)^m := by positivity
  have ep : 0 ≤ e := div_nonneg (pos s).le hp.le
  have eqe : (2:ℝ)^m * e = H s := by
    dsimp [e]
    field_simp
  have budget : (n:ℝ)*(24*e) ≤ 2*H s := by
    have hn' : 12*(n:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hn
    nlinarith only [mul_le_mul_of_nonneg_right hn' ep, eqe]
  have pay (j : Fin n) :
      d j + (if j = u then 2*H s else 0) ≤
        8*(g (q (v j)) - g (p (v j))) + 24*e := by
    obtain ⟨cc, hle⟩ := same j
    have ct : label (v j) = t := congrArg Prod.fst cc
    have cr : level (v j) % m = s % m :=
      congrArg (fun z : Fin (b^6+1) × Fin m => z.2.val) cc
    have hd : d j ≤ 2*H (level (v j)) := (size (v j)).2
    by_cases L : level (v j) = s
    · have hg := good (v j)
      rw [L, ct] at hg
      change H s / 2 ≤ g (q (v j)) - g (p (v j)) at hg
      rw [L] at hd
      split_ifs <;> linarith only [hg, hd, ep, (pos s).le]
    · have hju : j ≠ u := by rintro rfl; exact L rfl
      rw [if_neg hju]
      have gap := level_gap (lt_of_le_of_ne hle L) cr
      have lac : (2:ℝ)^m * H (level (v j)) ≤ H s := calc
        _ = (2:ℝ)^(level (v j)+m)*r := by dsimp [H]; rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) gap) hr.le
      have small : H (level (v j)) ≤ e := by
        by_contra! h
        nlinarith only [lac, eqe, mul_pos hp (sub_pos.mpr h)]
      have hg := lip s t (p (v j)) (q (v j))
      change g (p (v j)) - g (q (v j)) ≤ d j at hg
      linarith only [small, ep, hg, hd]
  have T : (∑ j, d j) + 2*H s ≤
      8*((∑ j, g (q (v j))) - ∑ j, g (p (v j))) + (n:ℝ)*(24*e) := by
    simpa [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => pay j)
  have C := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => lip s t (q (v j)) (p (v (π j))))
  change (∑ j, (g (q (v j)) - g (p (v (π j))))) ≤ _ at C
  rw [Finset.sum_sub_distrib, Equiv.sum_comp π (fun j => g (p (v j)))] at C
  change (∑ j, d j) ≤ _
  linarith only [T, budget, C]

end DemandCycleLength
```
