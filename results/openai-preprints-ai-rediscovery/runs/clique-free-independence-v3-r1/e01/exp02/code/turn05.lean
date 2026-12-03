import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


private theorem occupancy_count_bound {ι : Type*} (s : Finset ι) (k : ι → ℕ)
    (m : ℕ) (hs : s.Nonempty)
    (hbig : (2 : ℝ) ^ m ≤ (s.card : ℝ) ^ 2)
    (hmass : (∑ i ∈ s, (1 / 4 : ℝ) ^ k i) ≤ (5 / 4 : ℝ) ^ m) :
    (m : ℝ) * s.card ≤ 12 * ∑ i ∈ s, (k i : ℝ) := by
  classical
  let Z : ℝ := s.card
  let W : ℝ := (5 / 4 : ℝ) ^ m
  let w : ι → ℝ := fun i => (4 : ℝ)⁻¹ ^ k i
  have hZ : 0 < Z := by
    dsimp [Z]
    exact_mod_cast Finset.card_pos.mpr hs
  have hW : 0 < W := by dsimp [W]; positivity
  have hw (i : ι) : 0 < w i := by dsimp [w]; positivity
  have hpoint (i : ι) :
      Real.log Z - (k i : ℝ) * Real.log 4 - Real.log W ≤ (Z / W) * w i - 1 := by
    have hh := Real.log_le_sub_one_of_pos (mul_pos (div_pos hZ hW) (hw i))
    have hwl : Real.log (w i) = -((k i : ℝ) * Real.log 4) := by
      simp only [w, Real.log_pow, Real.log_inv, mul_neg]
    rw [Real.log_mul (div_pos hZ hW).ne' (hw i).ne', Real.log_div hZ.ne' hW.ne', hwl] at hh
    linarith
  have hsum :
      Z * Real.log Z - (∑ i ∈ s, (k i : ℝ)) * Real.log 4 - Z * Real.log W ≤
        (Z / W) * (∑ i ∈ s, w i) - Z := by
    simpa only [Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.mul_sum, Finset.sum_mul] using
        (Finset.sum_le_sum (s := s) (fun i _ => hpoint i))
  have hmass' : (∑ i ∈ s, w i) ≤ W := by simpa only [W, w, one_div] using hmass
  have hratio : (Z / W) * (∑ i ∈ s, w i) ≤ Z := calc
    _ ≤ (Z / W) * W := mul_le_mul_of_nonneg_left hmass' (div_pos hZ hW).le
    _ = Z := div_mul_cancel₀ _ hW.ne'
  have hlogZ : (m : ℝ) * Real.log 2 ≤ 2 * Real.log Z := by
    simpa [Z, Real.log_pow] using
      (Real.log_le_log (show 0 < (2 : ℝ) ^ m by positivity) hbig)
  have h3 : 3 * Real.log (5 / 4 : ℝ) ≤ Real.log 2 := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by norm_num : 0 < (5 / 4 : ℝ) ^ 3)
        (by norm_num : (5 / 4 : ℝ) ^ 3 ≤ 2))
  have h4 : Real.log 4 = 2 * Real.log 2 := calc
    _ = Real.log ((2 : ℝ) ^ 2) := by norm_num
    _ = _ := by rw [Real.log_pow]; norm_num
  have hlogW : Real.log W = (m : ℝ) * Real.log (5 / 4 : ℝ) := Real.log_pow _ _
  rw [h4, hlogW] at hsum
  have hkey : ((m : ℝ) * Z) * Real.log 2 ≤
      (12 * ∑ i ∈ s, (k i : ℝ)) * Real.log 2 := by
    have h2 := mul_le_mul_of_nonneg_left hlogZ hZ.le
    have hc := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Z * (m : ℝ) by positivity)
    nlinarith only [h2, hc, hsum, hratio]
  by_contra! hn
  exact (not_lt_of_ge hkey)
    (mul_lt_mul_of_pos_right hn (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

theorem occupancy_large_cube {V : Type*} [DecidableEq V] (S A : Finset V)
    (F : Finset (Finset V)) (hA : S.card ≤ 2 * A.card)
    (hl : A.powerset ⊆ F) (hu : F ⊆ S.powerset) :
    (S.card : ℝ) * F.card ≤ 12 * ∑ t ∈ F, (t.card : ℝ) := by
  classical
  apply occupancy_count_bound F (fun t => t.card) S.card
  · exact ⟨∅, hl (Finset.mem_powerset.mpr (Finset.empty_subset _))⟩
  · have hcard : 2 ^ A.card ≤ F.card := by
      simpa only [Finset.card_powerset] using Finset.card_le_card hl
    have hb : (2 : ℕ) ^ S.card ≤ F.card ^ 2 := calc
      _ ≤ 2 ^ (2 * A.card) := by gcongr <;> first | exact hA | decide
      _ = (2 ^ A.card) ^ 2 := by rw [← pow_mul, Nat.mul_comm A.card 2]
      _ ≤ _ := by gcongr
    exact_mod_cast hb
  · have hgen : (∑ t ∈ S.powerset, (1 / 4 : ℝ) ^ t.card) =
        ((1 / 4 : ℝ) + 1) ^ S.card := by
      first
      | simpa [add_comm] using (Finset.prod_add_one (fun _ : V => (1 / 4 : ℝ)) S).symm
      | simpa [add_comm] using (Finset.prod_one_add (fun _ : V => (1 / 4 : ℝ)) S).symm
      | simpa [add_comm] using (Finset.prod_add (fun _ : V => (1 / 4 : ℝ))
          (fun _ : V => (1 : ℝ)) S).symm
    calc
      _ ≤ ∑ t ∈ S.powerset, (1 / 4 : ℝ) ^ t.card :=
        Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
      _ = (5 / 4 : ℝ) ^ S.card := by rw [hgen]; norm_num

namespace Occupancy

theorem local_score {D Z K : ℝ} {m : ℕ}
    (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hsize : Z ≤ (2 : ℝ) ^ m)
    (hmean : (m : ℝ) * Z ≤ 12 * K) :
    (1 + Z) * Real.log D ≤ 24 * (D + K) := by
  have hpD : 0 < D := by linarith
  have hpZ : 0 < Z := by linarith
  have hlZ : Real.log Z ≤ (m : ℝ) := calc
    _ ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hpZ hsize
    _ = (m : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      (Nat.cast_nonneg _)
    _ = _ := mul_one _
  have ht := Real.log_le_sub_one_of_pos (div_pos hpD hpZ)
  rw [Real.log_div hpD.ne' hpZ.ne'] at ht
  have ha := mul_le_mul_of_nonneg_right ht hpZ.le
  simp only [sub_mul, div_mul_cancel₀ _ hpZ.ne', one_mul] at ha
  have hb := mul_le_mul_of_nonneg_right hlZ hpZ.le
  have hc := mul_le_mul_of_nonneg_right hZ (Real.log_nonneg hD)
  nlinarith only [ha, hb, hc, hmean, hpZ, hpD]

def Independent {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

noncomputable def choices {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter (Independent G)

@[simp] theorem mem_choices {V : Type*} {G : SimpleGraph V} {s S : Finset V} :
    s ∈ choices G S ↔ s ⊆ S ∧ Independent G s := by
  classical
  simp [choices]

noncomputable def available {V : Type*} (G : SimpleGraph V) (N o : Finset V) :
    Finset V := by
  classical
  exact N.filter (fun x => ∀ y ∈ o, ¬ G.Adj x y)

@[simp] theorem mem_available {V : Type*} {G : SimpleGraph V} {N o : Finset V} {x : V} :
    x ∈ available G N o ↔ x ∈ N ∧ ∀ y ∈ o, ¬ G.Adj x y := by
  classical
  simp [available]

noncomputable def fiber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) : Finset (Finset V) :=
  (choices G Finset.univ).filter (fun t => t \ insert v N = o)

@[simp] theorem mem_fiber {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {N o t : Finset V} :
    t ∈ fiber G v N o ↔ Independent G t ∧ t \ insert v N = o := by
  simp [fiber]

theorem fiber_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (ho : Independent G o) (hsep : ∀ x ∈ o, x ≠ v ∧ x ∉ N) :
    fiber G v N o = insert (insert v o)
      ((choices G (available G N o)).image (fun j => j ∪ o)) := by
  classical
  have strip (t : Finset V) (he : t \ insert v N = o) (x : V) :
      x ∈ o ↔ x ∈ t ∧ x ≠ v ∧ x ∉ N := by
    rw [← he]
    simp [not_or]
  ext t
  rw [mem_fiber, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨ht, he⟩
    by_cases hv : v ∈ t
    · left
      ext x
      rw [Finset.mem_insert]
      have hn (hx : x ∈ t) (hxn : x ∈ N) := ht v hv x hx ((hN x).mp hxn)
      have hh := strip t he x
      by_cases h : x = v
      · subst x; tauto
      · tauto
    · right
      refine ⟨t ∩ N, mem_choices.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨hxt, hxn⟩ := Finset.mem_inter.mp hx
        exact mem_available.mpr ⟨hxn, fun y hy => ht x hxt y ((strip t he y).mp hy).1⟩
      · intro x hx y hy
        exact ht x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        have hh := strip t he x
        by_cases h : x = v
        · subst x; tauto
        · tauto
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · constructor
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with ha | ha <;>
          rcases Finset.mem_insert.mp hb with hb | hb
        · simp [ha, hb]
        · subst a
          exact fun h => (hsep b hb).2 ((hN b).mpr h)
        · subst b
          exact fun h => (hsep a ha).2 ((hN a).mpr h.symm)
        · exact ho a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        have hh := hsep x
        tauto
    · obtain ⟨hjs, hji⟩ := mem_choices.mp hj
      have hit (x : V) (hx : x ∈ j) :
          x ∈ N ∧ ∀ y ∈ o, ¬ G.Adj x y := mem_available.mp (hjs hx)
      constructor
      · intro a ha b hb
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact hji a ha b hb
        · exact (hit a ha).2 b hb
        · exact fun h => (hit b hb).2 a ha h.symm
        · exact ho a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
        have hh := hsep x
        have hn := fun hx : x ∈ j => (hit x hx).1
        tauto

noncomputable def score {V : Type*} [DecidableEq V] (D : ℝ) (v : V)
    (N t : Finset V) : ℝ :=
  (if v ∈ t then D else 0) + ((t ∩ N).card : ℝ)

theorem fiber_score {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (ho : Independent G o) (hsep : ∀ x ∈ o, x ≠ v ∧ x ∉ N)
    (D : ℝ) (hD : 1 ≤ D)
    (hm : ((available G N o).card : ℝ) * (choices G (available G N o)).card ≤
      12 * ∑ j ∈ choices G (available G N o), (j.card : ℝ)) :
    ((fiber G v N o).card : ℝ) * Real.log D ≤
      24 * ∑ t ∈ fiber G v N o, score D v N t := by
  let S := available G N o
  let F := choices G S
  have hv : v ∉ N := by rw [hN]; simp
  have hjN {j : Finset V} (hj : j ∈ F) {x : V} (hx : x ∈ j) : x ∈ N :=
    (mem_available.mp ((mem_choices.mp hj).1 hx)).1
  have restore (j : Finset V) (hj : j ∈ F) : (j ∪ o) ∩ N = j := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    have hn := fun hx : x ∈ j => hjN hj hx
    have hh := fun hx : x ∈ o => (hsep x hx).2
    tauto
  have hvj (j : Finset V) (hj : j ∈ F) : v ∉ j ∪ o := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hv (hjN hj h)
    · exact (hsep v h).1 rfl
  have hno : insert v o ∉ F.image (fun j => j ∪ o) := by
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    apply hvj j hj
    rw [he]
    exact Finset.mem_insert_self _ _
  have hs (f : Finset V → ℝ) :
      ∑ t ∈ fiber G v N o, f t = f (insert v o) + ∑ j ∈ F, f (j ∪ o) := by
    rw [fiber_eq G v N o hN ho hsep, Finset.sum_insert hno, Finset.sum_image]
    intro a ha b hb hab
    exact (restore a ha).symm.trans
      ((congrArg (fun q : Finset V => q ∩ N) hab).trans (restore b hb))
  have hc : ((fiber G v N o).card : ℝ) = 1 + F.card := by
    simpa [nsmul_eq_mul] using hs (fun _ => (1 : ℝ))
  have hi : insert v o ∩ N = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | hx, hn⟩
    · exact hv hn
    · exact (hsep x hx).2 hn
  have hsi : score D v N (insert v o) = D := by simp [score, hi]
  have hsj (j : Finset V) (hj : j ∈ F) : score D v N (j ∪ o) = (j.card : ℝ) := by
    simp [score, hvj j hj, restore j hj]
  have he : ∅ ∈ F := mem_choices.mpr ⟨Finset.empty_subset _, by
    intro x hx
    exact (Finset.notMem_empty _ hx).elim⟩
  have h1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨_, he⟩
  have hsub : F ⊆ S.powerset := fun _ hj => Finset.mem_powerset.mpr (mem_choices.mp hj).1
  have h2 : F.card ≤ 2 ^ S.card := by
    simpa only [Finset.card_powerset] using Finset.card_le_card hsub
  rw [hc, hs, hsi, Finset.sum_congr rfl hsj]
  exact local_score hD (by exact_mod_cast h1) (by exact_mod_cast h2) hm

theorem vertex_score {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (D : ℝ) (hD : 1 ≤ D)
    (hm : ∀ o : Finset V, Independent G o → (∀ x ∈ o, x ≠ v ∧ x ∉ N) →
      ((available G N o).card : ℝ) * (choices G (available G N o)).card ≤
        12 * ∑ j ∈ choices G (available G N o), (j.card : ℝ)) :
    ((choices G Finset.univ).card : ℝ) * Real.log D ≤
      24 * ∑ t ∈ choices G Finset.univ, score D v N t := by
  have part (f : Finset V → ℝ) :
      ∑ o : Finset V, ∑ t ∈ fiber G v N o, f t = ∑ t ∈ choices G Finset.univ, f t := by
    simp only [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hall (o : Finset V) :
      ∑ _t ∈ fiber G v N o, Real.log D ≤ 24 * ∑ t ∈ fiber G v N o, score D v N t := by
    by_cases he : (fiber G v N o).Nonempty
    · obtain ⟨t, ht⟩ := he
      obtain ⟨hit, hdiff⟩ := mem_fiber.mp ht
      have hout (x : V) (hx : x ∈ o) : x ∈ t ∧ x ≠ v ∧ x ∉ N := by
        rw [← hdiff] at hx
        simpa [not_or] using hx
      have hi : Independent G o :=
        fun x hx y hy => hit x (hout x hx).1 y (hout y hy).1
      have hsep := fun x hx => (hout x hx).2
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        fiber_score G v N o hN hi hsep D hD (hm o hi hsep)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hall o)
  rw [← Finset.mul_sum, part, part] at hh
  simpa only [Finset.sum_const, nsmul_eq_mul] using hh

theorem bipartite_mass {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (S L R : Finset V) (hcov : S ⊆ L ∪ R) (hL : Independent G L)
    (hR : Independent G R) :
    (S.card : ℝ) * (choices G S).card ≤ 12 * ∑ j ∈ choices G S, (j.card : ℝ) := by
  have half (A : Finset V) (hsub : A ⊆ S) (hi : Independent G A)
      (hc : S.card ≤ 2 * A.card) :
      (S.card : ℝ) * (choices G S).card ≤ 12 * ∑ j ∈ choices G S, (j.card : ℝ) := by
    apply occupancy_large_cube S A _ hc
    · intro t ht
      have h := Finset.mem_powerset.mp ht
      exact mem_choices.mpr ⟨h.trans hsub, fun x hx y hy => hi x (h hx) y (h hy)⟩
    · intro t ht
      exact Finset.mem_powerset.mpr (mem_choices.mp ht).1
  have hsum : S.card ≤ (S ∩ L).card + (S ∩ R).card := calc
    _ ≤ ((S ∩ L) ∪ (S ∩ R)).card := Finset.card_le_card (by
      intro x hx
      rcases Finset.mem_union.mp (hcov hx) with hl | hr
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hl⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hr⟩)))
    _ ≤ _ := Finset.card_union_le _ _
  by_cases hc : S.card ≤ 2 * (S ∩ L).card
  · exact half _ (fun _ hx => (Finset.mem_inter.mp hx).1)
      (fun x hx y hy => hL x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2) hc
  · exact half (S ∩ R) (fun _ hx => (Finset.mem_inter.mp hx).1)
      (fun x hx y hy => hR x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2) (by omega)

theorem total_score {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (N : V → Finset V) (hN : ∀ v x, x ∈ N v ↔ G.Adj v x)
    (D : ℝ) (hmax : ∀ v, ((N v).card : ℝ) ≤ D) (t : Finset V) :
    ∑ v : V, score D v (N v) t ≤ 2 * D * t.card := by
  have hf (S : Finset V) : Finset.univ.filter (fun v => v ∈ S) = S := by ext; simp
  have hfirst : ∑ v : V, (if v ∈ t then D else 0) = (t.card : ℝ) * D := by
    rw [← Finset.sum_filter, hf]
    simp [nsmul_eq_mul]
  have hi (v : V) :
      ((t ∩ N v).card : ℝ) = ∑ x ∈ t, if x ∈ N v then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    have he : t.filter (fun x => x ∈ N v) = t ∩ N v := by ext; simp
    simp [he]
  have hn (x : V) : ∑ v : V, (if x ∈ N v then (1 : ℝ) else 0) = ((N x).card : ℝ) := calc
    _ = ∑ v : V, if v ∈ N x then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      have hh : x ∈ N v ↔ v ∈ N x :=
        ⟨fun h => (hN x v).mpr ((hN v x).mp h).symm,
         fun h => (hN v x).mpr ((hN x v).mp h).symm⟩
      by_cases h : x ∈ N v
      · simp only [if_pos h, if_pos (hh.mp h)]
      · simp only [if_neg h, if_neg (mt hh.mpr h)]
    _ = _ := by rw [← Finset.sum_filter, hf]; simp
  have hsecond : ∑ v : V, ((t ∩ N v).card : ℝ) ≤ (t.card : ℝ) * D := calc
    _ = ∑ x ∈ t, ∑ v : V, if x ∈ N v then (1 : ℝ) else 0 := by
      simp_rw [hi]
      rw [Finset.sum_comm]
    _ ≤ ∑ _x ∈ t, D := Finset.sum_le_sum (fun x _ => by rw [hn]; exact hmax x)
    _ = _ := by simp [nsmul_eq_mul]
  simp only [score, Finset.sum_add_distrib, hfirst]
  linarith

theorem bipartite_global {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (N : V → Finset V) (hN : ∀ v x, x ∈ N v ↔ G.Adj v x)
    (D : ℝ) (hD : 1 ≤ D) (hmax : ∀ v, ((N v).card : ℝ) ≤ D)
    (hbip : ∀ v, ∃ L R : Finset V, N v ⊆ L ∪ R ∧ Independent G L ∧ Independent G R)
    (A : ℝ) (hA : ∀ t : Finset V, Independent G t → (t.card : ℝ) ≤ A) :
    (Fintype.card V : ℝ) * Real.log D ≤ 48 * D * A := by
  let C := choices G (Finset.univ : Finset V)
  have hvert (v : V) : (C.card : ℝ) * Real.log D ≤ 24 * ∑ t ∈ C, score D v (N v) t := by
    apply vertex_score G v (N v) (hN v) D hD
    intro o _ _
    obtain ⟨L, R, hcov, hL, hR⟩ := hbip v
    exact bipartite_mass G _ L R (fun _ hx => hcov (mem_available.mp hx).1) hL hR
  have he : ∅ ∈ C := mem_choices.mpr ⟨Finset.empty_subset _, by
    intro x hx
    exact (Finset.notMem_empty _ hx).elim⟩
  have hc : (0 : ℝ) < C.card := by
    exact_mod_cast Finset.card_pos.mpr (show C.Nonempty from ⟨_, he⟩)
  have ht (t : Finset V) (hit : t ∈ C) : ∑ v : V, score D v (N v) t ≤ 2 * D * A :=
    (total_score G N hN D hmax t).trans
      (mul_le_mul_of_nonneg_left (hA t (mem_choices.mp hit).2) (by linarith))
  have hs : ∑ v : V, ∑ t ∈ C, score D v (N v) t ≤ (C.card : ℝ) * (2 * D * A) := calc
    _ = ∑ t ∈ C, ∑ v : V, score D v (N v) t := by rw [Finset.sum_comm]
    _ ≤ ∑ _t ∈ C, 2 * D * A := Finset.sum_le_sum ht
    _ = _ := by simp [nsmul_eq_mul]
  have hv : (Fintype.card V : ℝ) * ((C.card : ℝ) * Real.log D) ≤
      24 * ∑ v : V, ∑ t ∈ C, score D v (N v) t := calc
    _ = ∑ _v : V, (C.card : ℝ) * Real.log D := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ ∑ v : V, 24 * ∑ t ∈ C, score D v (N v) t :=
      Finset.sum_le_sum (fun v _ => hvert v)
    _ = _ := by rw [← Finset.mul_sum]
  by_contra! h
  have hbad := mul_lt_mul_of_pos_right h hc
  nlinarith only [hs, hv, hbad]

theorem locally_bipartite_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (N : V → Finset V) (hN : ∀ v x, x ∈ N v ↔ G.Adj v x)
    (D : ℝ) (hD : 1 ≤ D) (hmax : ∀ v, ((N v).card : ℝ) ≤ D)
    (hbip : ∀ v, ∃ L R : Finset V, N v ⊆ L ∪ R ∧ Independent G L ∧ Independent G R) :
    (Fintype.card V : ℝ) * Real.log D ≤ 48 * D * G.indepNum := by
  apply bipartite_global G N hN D hD hmax hbip
  intro t ht
  have hi : G.IsIndepSet (t : Set V) := by
    intro x hx y hy _
    exact ht x hx y hy
  exact_mod_cast (show t.card ≤ G.indepNum from hi.card_le_indepNum)

theorem subset_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (N : V → Finset V) (hN : ∀ v x, x ∈ N v ↔ G.Adj v x)
    (hbip : ∀ v, ∃ L R : Finset V, N v ⊆ L ∪ R ∧ Independent G L ∧ Independent G R)
    (S : Finset V) (D : ℝ) (hD : 1 ≤ D) (hs : ∀ v ∈ S, ((N v).card : ℝ) ≤ D) :
    (S.card : ℝ) * Real.log D ≤ 48 * D * G.indepNum := by
  let H : SimpleGraph ↥S := G.induce (S : Set V)
  let cut (L : Finset V) : Finset ↥S := Finset.univ.filter (fun x : ↥S => x.val ∈ L)
  have mem_cut (L : Finset V) (x : ↥S) : x ∈ cut L ↔ x.val ∈ L := by simp [cut]
  let e : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have card_cut (L : Finset V) : (cut L).card ≤ L.card := calc
    _ = ((cut L).map e).card := by simp
    _ ≤ _ := Finset.card_le_card (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact (mem_cut L y).mp hy)
  have hind (L : Finset V) (hi : Independent G L) : Independent H (cut L) :=
    fun x hx y hy => hi x.val ((mem_cut L x).mp hx) y.val ((mem_cut L y).mp hy)
  let M (v : ↥S) := cut (N v.val)
  have hM (v x : ↥S) : x ∈ M v ↔ H.Adj v x := (mem_cut _ _).trans (hN _ _)
  have hmax (v : ↥S) : ((M v).card : ℝ) ≤ D := calc
    _ ≤ ((N v.val).card : ℝ) := by exact_mod_cast card_cut (N v.val)
    _ ≤ _ := hs _ v.property
  have hb (v : ↥S) : ∃ L R : Finset ↥S, M v ⊆ L ∪ R ∧ Independent H L ∧ Independent H R := by
    obtain ⟨L, R, hcov, hL, hR⟩ := hbip v.val
    refine ⟨cut L, cut R, ?_, hind L hL, hind R hR⟩
    intro x hx
    rcases Finset.mem_union.mp (hcov ((mem_cut _ _).mp hx)) with hl | hr
    · exact Finset.mem_union.mpr (Or.inl ((mem_cut _ _).mpr hl))
    · exact Finset.mem_union.mpr (Or.inr ((mem_cut _ _).mpr hr))
  have hA (t : Finset ↥S) (ht : Independent H t) : (t.card : ℝ) ≤ G.indepNum := by
    have hi : G.IsIndepSet ((t.map e : Finset V) : Set V) := by
      intro x hx y hy _
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hy
      exact ht a ha b hb'
    have hh : (t.map e).card ≤ G.indepNum := hi.card_le_indepNum
    exact_mod_cast (show t.card ≤ G.indepNum by simpa using hh)
  simpa using bipartite_global H M hM D hD hmax hb (G.indepNum : ℝ) hA

theorem locally_bipartite_average {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbip : ∀ v : V, ∃ L R : Finset V,
      (∀ x, G.Adj v x → x ∈ L ∨ x ∈ R) ∧ Independent G L ∧ Independent G R)
    (hd : 2 ≤ averageDegree G) :
    (1 / 192 : ℝ) * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
      (G.indepNum : ℝ) := by
  classical
  let d := averageDegree G
  let N := fun v : V => G.neighborFinset v
  have hN (v x : V) : x ∈ N v ↔ G.Adj v x := by simp [N]
  have hd2 : 2 ≤ d := hd
  have hp : 0 < d := by linarith
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by
    intro hh
    norm_num [averageDegree, hh] at hd
  have hhand : (∑ v : V, (N v).card) = 2 * G.edgeFinset.card := by
    first
    | simpa [N] using G.sum_degrees_eq_twice_card_edges
    | change (∑ v : V, G.degree v) = _
      exact?
  have hsum : (∑ v : V, ((N v).card : ℝ)) = (Fintype.card V : ℝ) * d := calc
    _ = 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast hhand
    _ = _ := by
      rw [show d = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) by rfl,
        mul_comm (Fintype.card V : ℝ), div_mul_cancel₀ _ hn0]
  let S := Finset.univ.filter (fun v : V => ((N v).card : ℝ) ≤ 2 * d)
  have hS (v : V) : v ∈ S ↔ ((N v).card : ℝ) ≤ 2 * d := by simp [S]
  have hpt (v : V) : 2 * d ≤ (if v ∈ S then 2 * d else 0) + ((N v).card : ℝ) := by
    by_cases h : v ∈ S
    · simp [h]
    · simp only [if_neg h, zero_add]
      exact le_of_lt (lt_of_not_ge (fun hh => h ((hS v).mpr hh)))
  have hz : (∑ v : V, if v ∈ S then 2 * d else 0) = (S.card : ℝ) * (2 * d) := by
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v => v ∈ S) = S := by ext; simp
    simp [hf, nsmul_eq_mul]
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hpt v)
  simp only [Finset.sum_add_distrib, hz, hsum, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at hh
  have hhalf : (Fintype.card V : ℝ) ≤ 2 * S.card := by
    by_contra! h
    have he := mul_lt_mul_of_pos_right h hp
    nlinarith only [hh, he]
  have hb (v : V) : ∃ L R : Finset V, N v ⊆ L ∪ R ∧ Independent G L ∧ Independent G R := by
    obtain ⟨L, R, hc, hL, hR⟩ := hbip v
    exact ⟨L, R, fun x hx => Finset.mem_union.mpr (hc x ((hN v x).mp hx)), hL, hR⟩
  have hbound := subset_bound G N hN hb S (2 * d) (by linarith) (fun v hv => (hS v).mp hv)
  have hmono : Real.log d ≤ Real.log (2 * d) := Real.log_le_log hp (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hhalf (Real.log_nonneg (by linarith : 1 ≤ d))
  have h2 := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
  change (1 / 192 : ℝ) * (Fintype.card V : ℝ) * Real.log d / d ≤ _
  apply (div_le_iff₀ hp).mpr
  nlinarith only [h1, h2, hbound]

theorem triangle_free_average {V : Type} [Fintype V] (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) (hd : 2 ≤ averageDegree G) :
    (1 / 192 : ℝ) * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
      (G.indepNum : ℝ) := by
  classical
  apply locally_bipartite_average G _ hd
  intro v
  let N := G.neighborFinset v
  have hN (x : V) : x ∈ N ↔ G.Adj v x := by simp [N]
  have hi : Independent G N := by
    intro x hx y hy hxy
    have hvx := (hN x).mp hx
    have hvy := (hN y).mp hy
    have hc : G.IsNClique 3 ({v, x, y} : Finset V) := by
      constructor
      · intro a ha b hb hab
        change a ∈ ({v, x, y} : Finset V) at ha
        change b ∈ ({v, x, y} : Finset V) at hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
          subst a <;> subst b <;> first
          | exact (hab rfl).elim
          | assumption
          | exact hvx.symm
          | exact hvy.symm
          | exact hxy.symm
      · simp [hvx.ne, hvy.ne, hxy.ne]
    first | exact hfree _ hc | exact hfree hc | exact?
  exact ⟨N, N, fun x h => Or.inl ((hN x).mpr h), hi, hi⟩

end Occupancy



end Problem
