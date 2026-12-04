```lean
theorem robust_finite_amplification
    (F : Finset RealL2) (b : ℕ) (hF : DoublingAtMost (↑F : Set RealL2) b)
    (s η : ℝ) (hs : 0 < s) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hsep : ∀ x y : F, x ≠ y → s ≤ dist x y) (m : ℕ) :
    ∃ T : Finset RealL2, T.card = F.card ^ m ∧
      DoublingAtMost (↑T : Set RealL2) (max 1 (b ^ 2)) ∧
      ∀ A : Finset T, (F.card - 1) ^ m < A.card →
        ∃ (f : F → T) (a : ℝ), 0 < a ∧ (∀ x, f x ∈ A) ∧
          ∀ x y, (1 - η) * (a * dist x y) ≤ dist (f x) (f y) ∧
            dist (f x) (f y) ≤ (1 + η) * (a * dist x y) := by
  classical
  induction m with
  | zero =>
    let T : Finset RealL2 := {0}
    refine ⟨T, by simp [T], ?_, ?_⟩
    · intro x r hr
      refine ⟨{x}, by simpa using Nat.le_max_left 1 (b ^ 2), ?_⟩
      intro y _
      have hx : (x : RealL2) = 0 := by simpa [T] using x.property
      have hy : (y : RealL2) = 0 := by simpa [T] using y.property
      have he : y = x := Subtype.ext (hy.trans hx.symm)
      exact ⟨x, by simp, by rw [he, dist_self]; positivity⟩
    · intro A hA
      have hc : A.card ≤ 1 := by simpa [T] using Finset.card_le_univ A
      simp only [pow_zero] at hA
      omega
  | succ n ih =>
    obtain ⟨T, hcard, hT, hrob⟩ := ih
    let M : ℝ := (∑ w : T, ‖(w : RealL2)‖) + 1
    have hM : 0 < M := by dsimp only [M]; positivity
    have hMz (z : T) : ‖(z : RealL2)‖ ≤ M := by
      have H : ‖(z : RealL2)‖ ≤ ∑ w : T, ‖(w : RealL2)‖ :=
        Finset.single_le_sum
          (fun (w : T) (_ : w ∈ (Finset.univ : Finset T)) => norm_nonneg (w : RealL2))
          (Finset.mem_univ z)
      dsimp only [M]
      linarith only [H]
    let t := (η * s / 2) / M
    have ht : 0 < t := by dsimp only [t]; positivity
    have htM : t * M = η * s / 2 := div_mul_cancel₀ _ hM.ne'
    let g : F × T → RealL2 := fun p => (p.1 : RealL2) + t • (p.2 : RealL2)
    have jitter (x : F) (z : T) : dist (g (x,z)) (x : RealL2) ≤ η * s / 2 := calc
      dist (g (x,z)) (x : RealL2) = ‖t • (z : RealL2)‖ := by simp [g, dist_eq_norm]
      _ = t * ‖(z : RealL2)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ t * M := mul_le_mul_of_nonneg_left (hMz z) ht.le
      _ = _ := htM
    have near (x y : F) (z w : T) :
        dist x y ≤ dist (g (x,z)) (g (y,w)) + η * s ∧
        dist (g (x,z)) (g (y,w)) ≤ dist x y + η * s := by
      change dist (x : RealL2) (y : RealL2) ≤ _ ∧
        _ ≤ dist (x : RealL2) (y : RealL2) + η * s
      have A := dist_triangle (x : RealL2) (g (x,z)) (g (y,w))
      have B := dist_triangle (x : RealL2) (g (y,w)) (y : RealL2)
      have C := dist_triangle (g (x,z)) (x : RealL2) (y : RealL2)
      have D := dist_triangle (g (x,z)) (y : RealL2) (g (y,w))
      rw [dist_comm (x : RealL2) (g (x,z))] at A
      rw [dist_comm (y : RealL2) (g (y,w))] at D
      constructor <;> linarith only [A, B, C, D, jitter x z, jitter y w]
    have same (x : F) (z w : T) : dist (g (x,z)) (g (x,w)) = t * dist z w := by
      change dist ((x : RealL2) + t • (z : RealL2)) ((x : RealL2) + t • (w : RealL2)) =
        t * dist (z : RealL2) (w : RealL2)
      have H : ((x : RealL2) + t • (z : RealL2)) - ((x : RealL2) + t • (w : RealL2)) =
          t • ((z : RealL2) - (w : RealL2)) := by rw [smul_sub]; abel
      simp only [dist_eq_norm, H, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have heps : η * s ≤ s / 16 := by
      linarith only [mul_le_mul_of_nonneg_right hη' hs.le]
    have ginj : Function.Injective g := by
      rintro ⟨x,z⟩ ⟨y,w⟩ he
      have hh : dist (g (x,z)) (g (y,w)) = 0 := by simp [he]
      have hxy : x = y := by
        by_contra hne
        linarith only [hh, (near x y z w).1, hsep x y hne, heps, hs]
      subst y
      rw [same] at hh
      have hzw : z = w := dist_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht.ne')
      subst w
      rfl
    let e : (F × T) ↪ RealL2 := ⟨g, ginj⟩
    let W : Finset RealL2 := Finset.univ.map e
    let put (x : F) (z : T) : W :=
      ⟨g (x,z), Finset.mem_map.mpr ⟨(x,z), Finset.mem_univ _, rfl⟩⟩
    have onto (u : W) : ∃ (x : F) (z : T), put x z = u := by
      have hu : (u : RealL2) ∈ (Finset.univ : Finset (F × T)).map e := u.property
      obtain ⟨⟨x,z⟩, _, he⟩ := Finset.mem_map.mp hu
      exact ⟨x, z, Subtype.ext he⟩
    refine ⟨W, ?_, ?_, ?_⟩
    · simp [W, hcard, pow_succ, Nat.mul_comm]
    · intro u r hr
      obtain ⟨x,z,rfl⟩ := onto u
      by_cases small : r ≤ s / 2
      · obtain ⟨C,hC,hcover⟩ := hT z (r/t) (div_pos hr ht)
        refine ⟨C.image (put x), Finset.card_image_le.trans hC, ?_⟩
        intro v hv
        obtain ⟨y,w,rfl⟩ := onto v
        change dist (g (y,w)) (g (x,z)) < r at hv
        have hyx : y = x := by
          by_contra hne
          linarith only [(near y x w z).1, hsep y x hne, hv, heps, small, hs]
        subst y
        rw [same] at hv
        have hw : dist w z < r/t := (lt_div_iff₀ ht).mpr (by
          simpa only [mul_comm t] using hv)
        obtain ⟨c,hc,hcw⟩ := hcover w hw
        refine ⟨put x c, Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
        change dist (g (x,w)) (g (x,c)) < r/2
        rw [same]
        have H : dist w c < (r/2)/t := calc
          dist w c < (r/t)/2 := hcw
          _ = _ := by ring
        simpa only [mul_comm t] using (lt_div_iff₀ ht).mp H
      · have err : η * s ≤ r/8 := by linarith only [heps, small]
        obtain ⟨C,hC,hcover⟩ := partition_doubling_cover (↑F : Set RealL2) b hF x
          (3*r/8) (by positivity) 2
        refine ⟨C.image (fun c => put c z),
          Finset.card_image_le.trans (hC.trans (Nat.le_max_right 1 _)), ?_⟩
        intro v hv
        obtain ⟨y,w,rfl⟩ := onto v
        change dist (g (y,w)) (g (x,z)) < r at hv
        have hy : dist y x < (2 : ℝ)^2 * (3*r/8) := by
          linarith only [(near y x w z).1, hv, err, hr]
        obtain ⟨c,hc,hcy⟩ := hcover y hy
        refine ⟨put c z, Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
        change dist (g (y,w)) (g (c,z)) < r/2
        linarith only [(near y c w z).2, hcy, err]
    · intro A hA
      let B (x : F) : Finset T := Finset.univ.filter (fun z => put x z ∈ A)
      by_cases heavy : ∃ x : F, (F.card - 1)^n < (B x).card
      · obtain ⟨x,hx⟩ := heavy
        obtain ⟨f,a,ha,hm,hf⟩ := hrob (B x) hx
        refine ⟨fun y => put x (f y), t*a, mul_pos ht ha,
          fun y => (Finset.mem_filter.mp (hm y)).2, ?_⟩
        intro y y'
        change (1-η) * ((t*a) * dist y y') ≤ dist (g (x,f y)) (g (x,f y')) ∧
          dist (g (x,f y)) (g (x,f y')) ≤ (1+η) * ((t*a) * dist y y')
        simp only [same]
        obtain ⟨L,U⟩ := hf y y'
        constructor
        · calc
            _ = t * ((1-η) * (a * dist y y')) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left L ht.le
        · calc
            _ ≤ t * ((1+η) * (a * dist y y')) := mul_le_mul_of_nonneg_left U ht.le
            _ = _ := by ring
      by_cases full : ∀ x : F, (B x).Nonempty
      · choose z hz using full
        refine ⟨fun x => put x (z x), 1, by norm_num,
          fun x => (Finset.mem_filter.mp (hz x)).2, ?_⟩
        intro x y
        by_cases hxy : x = y
        · subst y
          simp
        have err := mul_le_mul_of_nonneg_left (hsep x y hxy) hη.le
        change (1-η) * (1 * dist x y) ≤ dist (g (x,z x)) (g (y,z y)) ∧
          dist (g (x,z x)) (g (y,z y)) ≤ (1+η) * (1 * dist x y)
        obtain ⟨L,U⟩ := near x y (z x) (z y)
        constructor <;> nlinarith only [L, U, err]
      · obtain ⟨o,ho⟩ := Classical.not_forall.mp full
        let I : Finset F := Finset.univ.erase o
        let C (x : F) := (B x).image (put x)
        have sub : A ⊆ I.biUnion C := by
          intro u hu
          obtain ⟨x,z,rfl⟩ := onto u
          have hz : z ∈ B x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          have hxo : x ≠ o := by
            intro he
            subst x
            exact ho ⟨z,hz⟩
          exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_erase.mpr ⟨hxo, Finset.mem_univ _⟩,
            Finset.mem_image.mpr ⟨z,hz,rfl⟩⟩
        have hI : I.card = F.card - 1 := by simp [I, Finset.card_erase_of_mem]
        have cap (x : F) : (C x).card ≤ (F.card - 1)^n :=
          Finset.card_image_le.trans (le_of_not_gt (fun h => heavy ⟨x,h⟩))
        have bound : A.card ≤ (F.card - 1)^(n+1) := calc
          A.card ≤ (I.biUnion C).card := Finset.card_le_card sub
          _ ≤ ∑ x ∈ I, (C x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ I, (F.card - 1)^n := Finset.sum_le_sum (fun x _ => cap x)
          _ = _ := by simp [hI, pow_succ, Nat.mul_comm]
        exact ((not_lt_of_ge bound) hA).elim
```
