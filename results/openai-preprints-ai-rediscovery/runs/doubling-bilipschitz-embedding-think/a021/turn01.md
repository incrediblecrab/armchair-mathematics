```lean
namespace DensityAmplification

open scoped BigOperators

private def LabelCover {I : Type} (f : I → RealL2) (B : ℕ) : Prop :=
  ∀ x : I, ∀ r : ℝ, 0 < r →
    ∃ C : Finset I, C.card ≤ B ∧
      ∀ y : I, dist (f y) (f x) < r →
        ∃ c ∈ C, dist (f y) (f c) < r / 2

private def ContainsCopy {I : Type} (S : Set RealL2) (ε : ℝ)
    (f : I → RealL2) (A : Finset I) : Prop :=
  ∃ (g : S → I) (t : ℝ), 0 < t ∧ (∀ x, g x ∈ A) ∧
    ∀ x y : S,
      (1 - ε) * t * dist x y ≤ dist (f (g x)) (f (g y)) ∧
      dist (f (g x)) (f (g y)) ≤ (1 + ε) * t * dist x y

private theorem large_fiber_or_transversal {X Y : Type} [Fintype X] [Fintype Y]
    (A : Finset (X × Y)) (m : ℕ)
    (hA : (Fintype.card X - 1) * m < A.card) :
    (∃ (i : X) (J : Finset Y), m < J.card ∧ ∀ u ∈ J, (i, u) ∈ A) ∨
    (∃ g : X → Y, ∀ i, (i, g i) ∈ A) := by
  classical
  let J (i : X) := Finset.univ.filter (fun u : Y => (i, u) ∈ A)
  by_cases H : ∃ i, m < (J i).card
  · obtain ⟨i, hi⟩ := H
    exact Or.inl ⟨i, J i, hi, fun u hu => (Finset.mem_filter.mp hu).2⟩
  · right
    have every (i : X) : ∃ u : Y, (i, u) ∈ A := by
      by_contra hmiss
      let K := (Finset.univ : Finset X).erase i
      let pts (j : X) := (J j).image (fun u => (j, u))
      have sub : A ⊆ K.biUnion pts := by
        rintro ⟨j, u⟩ hu
        have hji : j ≠ i := by
          intro he
          subst j
          exact hmiss ⟨u, hu⟩
        have hm : u ∈ J j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        exact Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
            Finset.mem_image.mpr ⟨u, hm, rfl⟩⟩
      have hc : A.card ≤ (Fintype.card X - 1) * m := calc
        A.card ≤ (K.biUnion pts).card := Finset.card_le_card sub
        _ ≤ ∑ j ∈ K, (pts j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ K, m := by
          apply Finset.sum_le_sum
          intro j _
          exact Finset.card_image_le.trans (le_of_not_gt (fun h => H ⟨j, h⟩))
        _ = (Fintype.card X - 1) * m := by
          simp [K, Finset.card_erase_of_mem, nsmul_eq_mul]
      exact (not_lt_of_ge hc) hA
    choose g hg using every
    exact ⟨g, hg⟩

set_option maxHeartbeats 1500000 in
private theorem build {S : Set RealL2} [Fintype S] [Nonempty S] {b : ℕ}
    (hb : DoublingAtMost S b) {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s)
    (hsep : ∀ i j : S, i ≠ j → s ≤ dist i j) (n : ℕ) :
    ∃ (I : Type) (fi : Fintype I) (_o : I) (f : I → RealL2),
      @Fintype.card I fi = (Fintype.card S)^n ∧ Function.Injective f ∧
      LabelCover f (max 1 (b^2)) ∧
      ∀ A : Finset I, (Fintype.card S - 1)^n < A.card → ContainsCopy S ε f A := by
  classical
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, (), (fun _ : Unit => (0 : RealL2)), ?_, ?_, ?_, ?_⟩
    · simp
    · intro x y _
      exact Subsingleton.elim _ _
    · intro x r hr
      refine ⟨{()}, ?_, ?_⟩
      · simpa only [Finset.card_singleton] using Nat.le_max_left 1 (b^2)
      · intro y _
        exact ⟨(), Finset.mem_singleton_self _, by simpa using half_pos hr⟩
    · intro A hA
      have h1 : A.card ≤ 1 := by simpa using Finset.card_le_univ A
      exact False.elim ((not_lt_of_ge h1) (by simpa only [pow_zero] using hA))
  | succ n ih =>
    obtain ⟨I, fi, o, f, hcI, hinj, cover, rich⟩ := ih
    letI : Fintype I := fi
    let M : ℝ := 1 + ∑ u : I, ‖f u‖
    have hsum : 0 ≤ ∑ u : I, ‖f u‖ := Finset.sum_nonneg fun u _ => norm_nonneg _
    have hM : 0 < M := by
      dsimp only [M]
      linarith only [hsum]
    have bound (u : I) : ‖f u‖ ≤ M := by
      have h : ‖f u‖ ≤ ∑ v : I, ‖f v‖ :=
        Finset.single_le_sum (fun v _ => norm_nonneg (f v)) (Finset.mem_univ u)
      dsimp only [M]
      linarith only [h]
    let η : ℝ := min (s/32) (ε*s/4)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hηs : η ≤ s/32 := min_le_left _ _
    have hηε : η ≤ ε*s/4 := min_le_right _ _
    let δ := η/M
    have hδ : 0 < δ := div_pos hη hM
    let p (u : S × I) : RealL2 := (u.1 : RealL2) + δ • f u.2
    have err (u : S × I) : dist (p u) (u.1 : RealL2) ≤ η := calc
      _ = δ * ‖f u.2‖ := by
        simp only [p, dist_eq_norm]
        rw [show (u.1 : RealL2) + δ • f u.2 - (u.1 : RealL2) = δ • f u.2 by abel,
          norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
      _ ≤ δ * M := mul_le_mul_of_nonneg_left (bound _) hδ.le
      _ = η := by
        dsimp only [δ]
        field_simp [hM.ne']
    have same (i : S) (u v : I) :
        dist (p (i,u)) (p (i,v)) = δ * dist (f u) (f v) := by
      simp only [dist_eq_norm]
      change ‖((i : RealL2) + δ • f u) - ((i : RealL2) + δ • f v)‖ =
        δ * ‖f u - f v‖
      rw [show ((i : RealL2) + δ • f u) - ((i : RealL2) + δ • f v) =
            δ • (f u - f v) by rw [smul_sub] <;> abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have cmp (x y : S × I) :
        dist x.1 y.1 - 2*η ≤ dist (p x) (p y) ∧
        dist (p x) (p y) ≤ dist x.1 y.1 + 2*η := by
      change dist (x.1 : RealL2) (y.1 : RealL2) - 2*η ≤ _ ∧
        _ ≤ dist (x.1 : RealL2) (y.1 : RealL2) + 2*η
      have A := err x
      have B := err y
      have A' := A
      have B' := B
      rw [dist_comm] at A' B'
      constructor
      · linarith only [A', B, dist_triangle (x.1 : RealL2) (p x) (y.1 : RealL2),
          dist_triangle (p x) (p y) (y.1 : RealL2)]
      · linarith only [A, B', dist_triangle (p x) (x.1 : RealL2) (p y),
          dist_triangle (x.1 : RealL2) (y.1 : RealL2) (p y)]
    refine ⟨S × I, inferInstance, (Classical.choice ‹Nonempty S›, o), p, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_prod, hcI, pow_succ, Nat.mul_comm]
    · rintro ⟨i,u⟩ ⟨j,v⟩ H
      by_cases e : i = j
      · subst j
        have hd := same i u v
        rw [H, dist_self] at hd
        have E : f u = f v :=
          dist_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_left hδ.ne')
        rw [hinj E]
      · exfalso
        have L := (cmp (i,u) (j,v)).1
        rw [H, dist_self] at L
        change dist i j - 2*η ≤ 0 at L
        linarith only [L, hsep i j e, hs, hηs]
    · rintro ⟨i,u⟩ r hr
      by_cases small : r ≤ s - 2*η
      · obtain ⟨C,cC,hC⟩ := cover u (r/δ) (div_pos hr hδ)
        refine ⟨C.image (fun v => (i,v)), Finset.card_image_le.trans cC, ?_⟩
        rintro ⟨j,v⟩ hy
        have e : j = i := by
          by_contra h
          have L := (cmp (j,v) (i,u)).1
          change dist j i - 2*η ≤ _ at L
          linarith only [L, hsep j i h, small, hy]
        subst j
        rw [same] at hy
        have near : dist (f v) (f u) < r/δ :=
          (lt_div_iff₀ hδ).2 (by simpa only [mul_comm] using hy)
        obtain ⟨c,hc,hd⟩ := hC v near
        refine ⟨(i,c), Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
        rw [same]
        rw [show (r/δ)/2 = (r/2)/δ by ring] at hd
        simpa only [mul_comm] using (lt_div_iff₀ hδ).mp hd
      · have big : 16*η < r := by linarith only [lt_of_not_ge small, hηs, hη]
        obtain ⟨C,cC,hC⟩ :=
          partition_doubling_cover S b hb i (3*r/8) (by positivity) 2
        refine ⟨C.image (fun j => (j,o)),
          Finset.card_image_le.trans (cC.trans (Nat.le_max_right 1 (b^2))), ?_⟩
        rintro ⟨j,v⟩ hy
        have L := (cmp (j,v) (i,u)).1
        change dist j i - 2*η ≤ _ at L
        obtain ⟨c,hc,hd⟩ := hC j (by linarith only [L, hy, big, hr])
        refine ⟨(c,o), Finset.mem_image.mpr ⟨c,hc,rfl⟩, ?_⟩
        have U := (cmp (j,v) (c,o)).2
        change _ ≤ dist j c + 2*η at U
        linarith only [U, hd, big]
    · intro A hA
      have hA' : (Fintype.card S - 1) * (Fintype.card S - 1)^n < A.card := by
        simpa only [pow_succ, Nat.mul_comm] using hA
      rcases large_fiber_or_transversal A _ hA' with ⟨i,J,hJ,hinc⟩ | ⟨g,hg⟩
      · obtain ⟨v,t,ht,hv,hd⟩ := rich J hJ
        refine ⟨fun j => (i,v j), δ*t, mul_pos hδ ht, fun j => hinc _ (hv j), ?_⟩
        intro j k
        rw [same]
        obtain ⟨L,U⟩ := hd j k
        constructor
        · calc
            _ = δ * ((1-ε)*t*dist j k) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left L hδ.le
        · calc
            _ ≤ δ * ((1+ε)*t*dist j k) := mul_le_mul_of_nonneg_left U hδ.le
            _ = _ := by ring
      · refine ⟨fun j => (j,g j), 1, zero_lt_one, hg, ?_⟩
        intro j k
        by_cases e : j = k
        · subst k
          simp
        · obtain ⟨L,U⟩ := cmp (j,g j) (k,g k)
          change dist j k - 2*η ≤ _ at L
          change _ ≤ dist j k + 2*η at U
          have H := mul_le_mul_of_nonneg_left (hsep j k e) hε.le
          constructor <;> nlinarith only [H, hηε, L, U, hη.le]

/-- Amplifies a finite obstruction against deletion of points. For a `q`-point seed,
the fraction that can survive without an approximate similarity copy is at most
`((q-1)/q)^n`, while the doubling bound is independent of `n` and `ε`. -/
theorem finite_density_amplifier (S : Set RealL2) [Fintype S] [Nonempty S]
    {b : ℕ} (hb : DoublingAtMost S b) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    ∃ T : Finset RealL2, T.card = (Fintype.card S)^n ∧
      DoublingAtMost (↑T : Set RealL2) (max 1 (b^2)) ∧
      ∀ A : Finset RealL2, A ⊆ T → (Fintype.card S - 1)^n < A.card →
        ∃ (g : S → RealL2) (t : ℝ), 0 < t ∧ (∀ x, g x ∈ A) ∧
          ∀ x y : S, (1 - ε) * t * dist x y ≤ dist (g x) (g y) ∧
            dist (g x) (g y) ≤ (1 + ε) * t * dist x y := by
  classical
  let w (a : S × S) : ℝ := if a.1 = a.2 then 1 else dist a.1 a.2
  have pos (a : S × S) : 0 < w a := by
    dsimp only [w]
    split_ifs with h
    · exact zero_lt_one
    · exact dist_pos.mpr h
  let vals := Finset.univ.image w
  have hn : vals.Nonempty := by
    let i := Classical.choice ‹Nonempty S›
    exact ⟨w (i,i), Finset.mem_image.mpr ⟨(i,i), Finset.mem_univ _, rfl⟩⟩
  let s := vals.min' hn
  have hs : 0 < s := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp
      (show s ∈ Finset.univ.image w from Finset.min'_mem vals hn)
    rw [← ha]
    exact pos a
  have sep (i j : S) (h : i ≠ j) : s ≤ dist i j := by
    have he : s ≤ w (i,j) :=
      Finset.min'_le vals _ (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩)
    simpa [w, h] using he
  obtain ⟨I,fi,_,f,hcard,hf,hC,hR⟩ := build hb hε hs sep n
  letI : Fintype I := fi
  let T := Finset.univ.image f
  have inc (i : I) : f i ∈ T := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let e (i : I) : (↑T : Set RealL2) := ⟨f i, inc i⟩
  have sur : Function.Surjective e := by
    rintro ⟨z,hz⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show z ∈ Finset.univ.image f from hz)
    exact ⟨i, Subtype.ext hi⟩
  refine ⟨T, ?_, ?_, ?_⟩
  · calc
      T.card = (Finset.univ : Finset I).card := Finset.card_image_of_injective _ hf
      _ = _ := by simpa only [Finset.card_univ] using hcard
  · intro x r hr
    obtain ⟨i,rfl⟩ := sur x
    obtain ⟨C,hc,H⟩ := hC i r hr
    refine ⟨C.image e, Finset.card_image_le.trans hc, ?_⟩
    intro y
    obtain ⟨j,rfl⟩ := sur y
    intro hy
    obtain ⟨c,hc',hd⟩ := H j hy
    exact ⟨e c, Finset.mem_image.mpr ⟨c,hc',rfl⟩, hd⟩
  · intro A hsub hlarge
    let J := Finset.univ.filter (fun i : I => f i ∈ A)
    have sub : A ⊆ J.image f := by
      intro z hz
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show z ∈ Finset.univ.image f from hsub hz)
      exact Finset.mem_image.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm ▸ hz⟩, hi⟩
    have hcJ : A.card ≤ J.card := (Finset.card_le_card sub).trans Finset.card_image_le
    obtain ⟨g,t,ht,hg,hd⟩ := hR J (lt_of_lt_of_le hlarge hcJ)
    exact ⟨fun x => f (g x), t, ht, fun x => (Finset.mem_filter.mp (hg x)).2, hd⟩

end DensityAmplification
```
