```lean
namespace SlabTrace.ChainThin

private theorem color_order {I : Type*} (A : Finset I) (t : I → ℝ)
    (E : I → I → Prop) (sym : ∀ i j, E i j → E j i) (K : ℕ)
    (pack : ∀ i ∈ A, ∀ B : Finset I, B ⊆ A →
      (∀ j ∈ B, t i ≤ t j ∧ E i j) → B.card ≤ K) :
    ∃ c : I → Fin (K+1), ∀ i ∈ A, ∀ j ∈ A, i ≠ j → E i j → c i ≠ c j := by
  classical
  have aux (n : ℕ) : ∀ B : Finset I, B ⊆ A → B.card ≤ n →
      ∃ c : I → Fin (K+1), ∀ i ∈ B, ∀ j ∈ B, i ≠ j → E i j → c i ≠ c j := by
    induction n with
    | zero =>
      intro B _ hn
      have he : B = ∅ := Finset.card_eq_zero.mp (by omega)
      exact ⟨fun _ => 0, by simp [he]⟩
    | succ n ih =>
      intro B hBA hn
      by_cases he : B.Nonempty
      · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image B t he
        let B' := B.erase i
        have sub : B' ⊆ B := Finset.erase_subset _ _
        have card : B'.card ≤ n := by
          dsimp [B']
          rw [Finset.card_erase_of_mem hi]
          omega
        obtain ⟨c, hc⟩ := ih B' (fun j hj => hBA (sub hj)) card
        let N := B'.filter (E i)
        have hN : N.card ≤ K := by
          apply pack i (hBA hi) N
          · intro j hj
            exact hBA (sub (Finset.mem_filter.mp hj).1)
          · intro j hj
            obtain ⟨mem, edge⟩ := Finset.mem_filter.mp hj
            exact ⟨hmin j (sub mem), edge⟩
        have fresh : ∃ a : Fin (K+1), a ∉ N.image c := by
          by_contra! h
          have hle : (Finset.univ : Finset (Fin (K+1))).card ≤ (N.image c).card :=
            Finset.card_le_card (fun a _ => h a)
          have hu := Finset.card_image_le (s := N) (f := c)
          simp only [Finset.card_univ, Fintype.card_fin] at hle
          omega
        obtain ⟨a, ha⟩ := fresh
        have diff (j : I) (hj : j ∈ B) (hne : j ≠ i) (edge : E i j) : a ≠ c j := by
          intro h
          exact ha (Finset.mem_image.mpr
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne,hj⟩,edge⟩,h.symm⟩)
        refine ⟨fun j => if j = i then a else c j, ?_⟩
        intro u hu v hv huv edge
        by_cases hui : u = i
        · subst u
          simpa [Ne.symm huv] using diff v hv (Ne.symm huv) edge
        by_cases hvi : v = i
        · subst v
          simpa [hui] using Ne.symm (diff u hu hui (sym u i edge))
        simpa [hui, hvi] using hc u (Finset.mem_erase.mpr ⟨hui,hu⟩)
          v (Finset.mem_erase.mpr ⟨hvi,hv⟩) huv edge
      · have hb : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
        exact ⟨fun _ => 0, by simp [hb]⟩
  exact aux A.card A (fun _ h => h) le_rfl

private theorem scale {S : Set RealL2} [Fintype S] {b m : ℕ} (hb : DoublingAtMost S b)
    {V : Type*} [PseudoMetricSpace V] (v : S → V) (t : S → ℝ)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (add : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (e R : ℝ) (he : 0 < e) (hR : e ≤ R)
    (size : 18*R < (2:ℝ)^m*(e/2))
    (thin : ∀ x y : S, Relation.ReflTransGen (fun u w : S => dist u w < e) x y →
      dist (v x) (v y) ≤ R) :
    ∃ c : S → Fin (b^m+1), (∀ x y, dist x y < e → c x = c y) ∧
      ∀ x y, 2*R ≤ dist x y → dist x y < 8*R →
        |t x - t y| < dist x y/2 → c x ≠ c y := by
  classical
  let E (x y : S) := dist x y < e
  have esym (x y : S) (h : E x y) : E y x := by
    change dist y x < e
    rw [dist_comm y x]
    exact h
  have rev {x y : S} (p : Relation.ReflTransGen E x y) : Relation.ReflTransGen E y x := by
    induction p with
    | refl => exact .refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (esym _ _ h)).trans ih
  let C (x : S) := Finset.univ.filter (Relation.ReflTransGen E x)
  have mem (x y : S) : y ∈ C x ↔ Relation.ReflTransGen E x y := by simp [C]
  have ne (x : S) : (C x).Nonempty := ⟨x, (mem ..).mpr .refl⟩
  let best (A : {s : Finset S // s.Nonempty}) :=
    Classical.choose (Finset.exists_max_image A.val t A.property)
  let tag (x : S) := best ⟨C x, ne x⟩
  have spec (x : S) : tag x ∈ C x ∧ ∀ y ∈ C x, t y ≤ t (tag x) :=
    Classical.choose_spec (Finset.exists_max_image (C x) t (ne x))
  have link (x : S) : Relation.ReflTransGen E x (tag x) := (mem ..).mp (spec x).1
  have same {x y : S} (p : Relation.ReflTransGen E x y) : tag x = tag y := by
    apply congrArg best
    apply Subtype.ext
    apply Finset.ext
    intro z
    rw [mem, mem]
    exact ⟨fun h => (rev p).trans h, fun h => p.trans h⟩
  have diameter {x y : S} (h : tag x = tag y) : dist (v x) (v y) ≤ R :=
    thin x y ((link x).trans (h ▸ rev (link y)))
  have upto (x : S) : t x ≤ t (tag x) := (spec x).2 x ((mem ..).mpr .refl)
  have cross {a b : S} (p : Relation.ReflTransGen E a b) (T : ℝ) (ha : t a ≤ T) :
      T ≤ t b → ∃ z, tag z = tag a ∧ |t z - T| < e := by
    induction p with
    | refl =>
      intro h
      exact ⟨a, rfl, by simpa [le_antisymm ha h] using he⟩
    | @tail x y path edge ih =>
      intro hy
      by_cases hx : T ≤ t x
      · exact ih hx
      · have jump := abs_lt.mp ((ht x y).trans_lt edge)
        exact ⟨y, (same (path.tail edge)).symm, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  let A := Finset.univ.image tag
  have belongs (x : S) : tag x ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have fixed (i : S) (hi : i ∈ A) : tag i = i := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hi
    exact (same (link x)).symm
  let conflict (i j : S) := ∃ x y : S, tag x = i ∧ tag y = j ∧ dist x y < 8*R
  have sym (i j : S) (h : conflict i j) : conflict j i := by
    obtain ⟨x,y,hx,hy,hxy⟩ := h
    exact ⟨y,x,hy,hx,by rwa [dist_comm]⟩
  have pack (i : S) (hi : i ∈ A) (B : Finset S) (_ : B ⊆ A)
      (later : ∀ j ∈ B, t i ≤ t j ∧ conflict i j) : B.card ≤ b^m := by
    have witness (j : S) (hj : j ∈ B) : ∃ z, tag z = j ∧ dist z i ≤ 18*R := by
      obtain ⟨ord,x,y,hx,hy,near⟩ := later j hj
      have tx := upto x
      rw [hx] at tx
      have time : ∃ z, tag z = j ∧ |t z - t i| ≤ 8*R := by
        by_cases h : t y ≤ t i
        · obtain ⟨z,hz,hzt⟩ := cross (link y) (t i) h (hy ▸ ord)
          exact ⟨z,hz.trans hy,by linarith⟩
        · refine ⟨y,hy,?_⟩
          rw [abs_of_nonneg (by linarith : 0 ≤ t y - t i)]
          linarith only [(abs_le.mp (ht x y)).1, tx, near]
      obtain ⟨z,hz,hzt⟩ := time
      have hzy := diameter (hz.trans hy.symm)
      have hxi := diameter (hx.trans (fixed i hi).symm)
      have hyx := hv y x
      rw [dist_comm y x] at hyx
      exact ⟨z,hz,by linarith only [hzt, add z i, hzy, hxi, hyx, near,
        dist_triangle (v z) (v y) (v i), dist_triangle (v y) (v x) (v i)]⟩
    let w (j : S) := if hj : j ∈ B then Classical.choose (witness j hj) else i
    have hw (j : S) (hj : j ∈ B) : tag (w j) = j ∧ dist (w j) i ≤ 18*R := by
      simpa [w,hj] using Classical.choose_spec (witness j hj)
    apply prism_pack_labels hb w (e/2) (by positivity) m i B
    · intro j hj
      exact (hw j hj).2.trans_lt size
    · intro j hj k hk hjk
      by_contra! h
      have ed : E (w j) (w k) := by change dist (w j) (w k) < e; linarith only [h]
      exact hjk ((hw j hj).1.symm.trans ((same (.single ed)).trans (hw k hk).1))
  obtain ⟨col, proper⟩ := color_order A t conflict sym (b^m) pack
  refine ⟨fun x => col (tag x), fun _ _ h => congrArg col (same (.single h)), ?_⟩
  intro x y lo hi htime
  have hne : tag x ≠ tag y := by
    intro eqt
    linarith only [diameter eqt, add x y, htime, lo]
  exact proper _ (belongs x) _ (belongs y) hne ⟨x,y,rfl,rfl,hi⟩

private theorem digits (r f : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (step : ∀ i, r (i+1) = 4*r i) (d : ℝ) (hd : 0 ≤ d)
    (binary : ∀ i, f i = 0 ∨ |f i| = r i)
    (quiet : ∀ i, d < r i → f i = 0) (n : ℕ) :
    |∑ i ∈ Finset.range n, f i| ≤ 4*d/3 ∧
      ∀ m < n, f m ≠ 0 → 2*r m/3 ≤ |∑ i ∈ Finset.range n, f i| := by
  let S (j : ℕ) := ∑ i ∈ Finset.range j, f i
  have ss (j : ℕ) : S (j+1) = S j + f j := Finset.sum_range_succ ..
  have leR (j : ℕ) : |f j| ≤ r j := by
    rcases binary j with h | h
    · simpa only [h, abs_zero] using (hr j).le
    · exact h.le
  have pref (j : ℕ) : |S j| ≤ r j / 3 := by
    induction j with
    | zero => simpa [S] using (div_nonneg (hr 0).le (by norm_num : (0:ℝ) ≤ 3))
    | succ j ih =>
      rw [ss, step]
      exact (abs_add_le ..).trans (by linarith only [ih, leR j])
  have mono : Monotone r := monotone_nat_of_le_succ (fun i => by
    rw [step]
    linarith only [hr i])
  change |S n| ≤ 4*d/3 ∧ ∀ m < n, f m ≠ 0 → 2*r m/3 ≤ |S n|
  induction n with
  | zero =>
    simp [S]
    linarith
  | succ n ih =>
    by_cases h : f n = 0
    · rw [ss, h, add_zero]
      refine ⟨ih.1, ?_⟩
      intro m hm hm'
      apply ih.2 m _ hm'
      by_contra! hle
      exact hm' ((show m = n by omega) ▸ h)
    · have hsize := (binary n).resolve_left h
      have hnd : r n ≤ d := le_of_not_gt (fun z => h (quiet n z))
      have U := abs_add_le (S n) (f n)
      have L := abs_add_le (S n + f n) (-(S n))
      rw [abs_neg, show S n + f n + -(S n) = f n by ring] at L
      rw [ss]
      refine ⟨by linarith only [U, pref n, hsize, hnd], ?_⟩
      intro m hm _
      have hmn := mono (show m ≤ n by omega)
      linarith only [L, pref n, hsize, hmn]

private theorem band (r : ℕ → ℝ) (step : ∀ i, r (i+1) = 4*r i)
    (d : ℝ) (lo : 2*r 0 ≤ d) (n : ℕ) (hi : d < 2*r n) :
    ∃ m < n, 2*r m ≤ d ∧ d < 8*r m := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases h : d < 2*r n
    · obtain ⟨m, hm, hband⟩ := ih h
      exact ⟨m, by omega, hband⟩
    · rw [step] at hi
      exact ⟨n, by omega, le_of_not_gt h, by linarith⟩

theorem uniform_chain_thin {S : Set RealL2} [Fintype S] {b m : ℕ}
    (hb : DoublingAtMost S b) {V : Type*} [PseudoMetricSpace V]
    (v : S → V) (t : S → ℝ) (L : ℝ) (hL : 1 ≤ L) (size : 36*L < (2:ℝ)^m)
    (ht : ∀ x y, |t x - t y| ≤ dist x y)
    (hv : ∀ x y, dist (v x) (v y) ≤ dist x y)
    (add : ∀ x y, dist x y ≤ |t x - t y| + dist (v x) (v y))
    (thin : ∀ e : ℝ, 0 < e → ∀ x y : S,
      Relation.ReflTransGen (fun u w : S => dist u w < e) x y →
        dist (v x) (v y) ≤ L*e) :
    ∃ f : S → EuclideanSpace ℝ (Fin (b^m+2)), ∀ x y,
      dist x y / (12*L) ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ (4*dist x y/3)*Real.sqrt ((b^m+2 : ℕ) : ℝ) := by
  classical
  have Lpos : 0 < L := by linarith
  let D := insert (1:ℝ) ((Finset.univ.image (fun p : S × S => dist p.1 p.2)).filter (0 < ·))
  have Dne : D.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let lo := D.min' Dne
  let hi := D.max' Dne
  have hlo : 0 < lo := by
    have hh := D.min'_mem Dne
    rcases Finset.mem_insert.mp hh with h | h
    · change 0 < D.min' Dne
      rw [h]
      norm_num
    · exact (Finset.mem_filter.mp h).2
  have within (x y : S) (hd : 0 < dist x y) : lo ≤ dist x y ∧ dist x y ≤ hi := by
    have mem : dist x y ∈ D := Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _,rfl⟩,hd⟩)
    exact ⟨Finset.min'_le _ _ mem, Finset.le_max' _ _ mem⟩
  let r (i : ℕ) := (4:ℝ)^i * (lo/(2*L))
  have hr (i : ℕ) : 0 < r i := by dsimp [r]; positivity
  have step (i : ℕ) : r (i+1) = 4*r i := by dsimp [r]; rw [pow_succ]; ring
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (hi/lo) (by norm_num : (1:ℝ) < 4)
  have eqrad (i : ℕ) : 2*(L*r i) = (4:ℝ)^i * lo := by
    dsimp [r]
    field_simp [ne_of_gt Lpos]
    <;> ring
  have one (i : ℕ) := scale hb v t ht hv add (r i) (L*r i) (hr i)
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (hr i).le)
    (m := m) (by nlinarith only [mul_lt_mul_of_pos_right size (hr i)])
    (thin _ (hr i))
  choose c quiet detect using one
  let bump (a : Fin (b^m+1)) (i : ℕ) (x : S) := if c i x = a then r i else 0
  let G (a : Fin (b^m+1)) (x : S) := ∑ i ∈ Finset.range n, bump a i x
  have cert (a : Fin (b^m+1)) (x y : S) :
      |G a x - G a y| ≤ 4*dist x y/3 ∧
      ∀ i < n, bump a i x - bump a i y ≠ 0 → 2*r i/3 ≤ |G a x - G a y| := by
    simp only [G, ← Finset.sum_sub_distrib]
    apply digits r _ hr step _ dist_nonneg
    · intro i
      by_cases hx : c i x = a <;> by_cases hy : c i y = a <;>
        simp [bump, hx, hy, abs_of_pos (hr i)]
    · intro i h
      simp [bump, quiet i x y h]
  let I := Option (Fin (b^m+1))
  let F (a : I) : S → ℝ := a.elim t G
  have upper (a : I) (x y : S) : |F a x - F a y| ≤ 4*dist x y/3 := by
    cases a with
    | none =>
      change |t x - t y| ≤ _
      linarith only [ht x y, dist_nonneg (x := x) (y := y)]
    | some a => exact (cert a x y).1
  have lower (x y : S) : ∃ a : I, dist x y/(12*L) ≤ |F a x - F a y| := by
    by_cases h : |t x - t y| < dist x y/2
    · have hd : 0 < dist x y := by linarith only [abs_nonneg (t x - t y),h]
      have W := within x y hd
      have small : 2*(L*r 0) ≤ dist x y := by simpa only [eqrad,pow_zero,one_mul] using W.1
      have large : dist x y < 2*(L*r n) := by
        rw [eqrad]
        exact W.2.trans_lt ((div_lt_iff₀ hlo).mp hn)
      obtain ⟨i,hin,l,u⟩ := band (fun j => L*r j)
        (fun j => by rw [step]; ring) _ small n large
      have diff := detect i x y l u h
      let a := c i x
      have sig : bump a i x - bump a i y ≠ 0 := by
        simp [bump,a,Ne.symm diff,ne_of_gt (hr i)]
      refine ⟨some a, le_trans ?_ ((cert a x y).2 i hin sig)⟩
      apply (div_le_iff₀ (by positivity : 0 < 12*L)).mpr
      linarith only [u]
    · refine ⟨none, ?_⟩
      change dist x y/(12*L) ≤ |t x - t y|
      apply (div_le_iff₀ (by positivity : 0 < 12*L)).mpr
      nlinarith only [le_of_not_gt h, abs_nonneg (t x - t y),
        mul_nonneg (abs_nonneg (t x - t y)) (sub_nonneg.mpr hL)]
  let e := Fintype.equivFin I
  let f (x : S) : EuclideanSpace ℝ (Fin (Fintype.card I)) :=
    WithLp.toLp 2 (fun j => F (e.symm j) x)
  let Q (k : ℕ) : Prop := ∃ g : S → EuclideanSpace ℝ (Fin k), ∀ x y,
      dist x y / (12*L) ≤ dist (g x) (g y) ∧
      dist (g x) (g y) ≤ (4*dist x y/3)*Real.sqrt (k : ℝ)
  have res : Q (Fintype.card I) := by
    refine ⟨f, fun x y => ?_⟩
    let B := 4*dist x y/3
    have B0 : 0 ≤ B := by dsimp [B]; positivity
    have eqd : dist (f x) (f y) =
        Real.sqrt (∑ j : Fin (Fintype.card I), (F (e.symm j) x - F (e.symm j) y)^2) := by
      rw [EuclideanSpace.dist_eq]
      simp [f,Real.dist_eq,sq_abs]
    rw [eqd]
    obtain ⟨i,hi'⟩ := lower x y
    constructor
    · refine hi'.trans ?_
      rw [← Real.sqrt_sq_eq_abs (F i x - F i y)]
      apply Real.sqrt_le_sqrt
      have H := Finset.single_le_sum (f := fun j : Fin (Fintype.card I) =>
        (F (e.symm j) x - F (e.symm j) y)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ (e i))
      simpa using H
    · have H : (∑ j : Fin (Fintype.card I), (F (e.symm j) x - F (e.symm j) y)^2) ≤
            B^2 * (Fintype.card I : ℝ) := calc
          _ ≤ ∑ _j : Fin (Fintype.card I), B^2 := by
            apply Finset.sum_le_sum
            intro j _
            simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (upper (e.symm j) x y) 2
          _ = _ := by simp [nsmul_eq_mul,mul_comm]
      exact (Real.sqrt_le_sqrt H).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq B0])
  have cardI : Fintype.card I = b^m+2 := by simp [I, Nat.add_assoc]
  exact Eq.mp (congrArg Q cardI) res

end SlabTrace.ChainThin
```
