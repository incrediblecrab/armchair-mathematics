```lean
namespace PlanarSquared.Full

def Cell {X : Type*} (p q : X → ℝ) (a b h : ℝ) (x : X) : Prop :=
  a ≤ p x ∧ p x < a+h ∧ b ≤ q x ∧ q x < b+h

theorem row_has_gap {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (n : ℕ) (hn : 5*L+2 ≤ (n : ℝ)) (a b h : ℝ) (hh : 0 < h) :
    ∃ i : Fin (n+1), ¬ ∃ x, Cell p q (a+(i.val : ℝ)*h) b h x := by
  classical
  by_contra H
  have filled (i : Fin (n+1)) : ∃ x, Cell p q (a+(i.val : ℝ)*h) b h x := by
    by_contra hi'
    exact H ⟨i, hi'⟩
  choose v hv using filled
  let w (i : ℕ) := v ⟨min i n, by omega⟩
  have loc (i : ℕ) (hi' : i ≤ n) : Cell p q (a+(i : ℝ)*h) b h (w i) := by
    simpa [w, min_eq_left hi'] using hv ⟨min i n, by omega⟩
  have cap {t B : ℝ} (ht : -B ≤ t) (ht' : t ≤ B) : t^2 ≤ B^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ B+t by linarith only [ht])]
  have step (i : ℕ) (hi' : i < n) : dist (w (i+1)) (w i) ≤ 5*h^2 := by
    obtain ⟨A,B,C,D⟩ := loc i hi'.le
    obtain ⟨E,F,G,J⟩ := loc (i+1) hi'
    push_cast at E F
    have U := cap (t := p (w (i+1))-p (w i)) (B := 2*h)
      (by linarith only [B,E,hh]) (by linarith only [A,F])
    have V := cap (t := q (w (i+1))-q (w i)) (B := h)
      (by linarith only [D,G]) (by linarith only [C,J])
    linarith only [lo (w (i+1)) (w i), U, V]
  have walk (j : ℕ) (hj : j ≤ n) : dist (w j) (w 0) ≤ (j : ℝ)*(5*h^2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have T := dist_triangle (w (j+1)) (w j) (w 0)
      have I := ih (by omega)
      have S := step j (by omega)
      push_cast
      linarith only [T,I,S]
  obtain ⟨_,B,_,_⟩ := loc 0 (Nat.zero_le n)
  obtain ⟨E,_,_,_⟩ := loc n le_rfl
  simp only [Nat.cast_zero, zero_mul, add_zero] at B
  have Hx : ((n : ℝ)-1)*h ≤ p (w n)-p (w 0) := by linarith only [B,E]
  have H0 : 0 ≤ ((n : ℝ)-1)*h := mul_nonneg (by linarith only [hn,hL]) hh.le
  have lb := pow_le_pow_left₀ H0 Hx 2
  have ub := (hi (w n) (w 0)).trans (mul_le_mul_of_nonneg_left (walk n le_rfl) hL)
  have both : ((n : ℝ)-1)^2*h^2 ≤ (5*L*(n : ℝ))*h^2 := by
    nlinarith only [lb,ub,sq_nonneg (q (w n)-q (w 0))]
  have strict : 5*L*(n : ℝ) < ((n : ℝ)-1)^2 := by
    nlinarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sub_nonneg.mpr hn)]
  exact (not_lt_of_ge both) (mul_lt_mul_of_pos_right strict (by positivity))

private theorem slab {a h x : ℝ} (m : ℕ) (hl : a ≤ x) (hu : x < a + (m : ℝ)*h) :
    ∃ i : Fin m, a + (i.val : ℝ)*h ≤ x ∧ x < a + (i.val : ℝ)*h + h := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero] at hu
    exact False.elim ((not_lt_of_ge hl) hu)
  | succ m ih =>
    by_cases H : x < a + (m : ℝ)*h
    · obtain ⟨i, hi, hi'⟩ := ih H
      exact ⟨i.castSucc, hi, hi'⟩
    · refine ⟨Fin.last m, le_of_not_gt H, ?_⟩
      change x < a + (m : ℝ)*h + h
      push_cast at hu
      linarith only [hu]

theorem grid_packing {X ι : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (m : ℕ) (hm : 0 < m)
    (gap : ∀ a b h : ℝ, 0 < h →
      ∃ j : Fin m, ¬ ∃ x, Cell p q (a+(j.val : ℝ)*h) b h x)
    (w : ι → X) (h : ℝ) (hh : 0 < h)
    (t : ℕ) (a b : ℝ) (A : Finset ι)
    (loc : ∀ i ∈ A, Cell p q a b ((m : ℝ)^t*h) (w i))
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → 2*h^2 < dist (w i) (w j)) :
    A.card ≤ (m*m-1)^t := by
  classical
  induction t generalizing a b A with
  | zero =>
    simp only [pow_zero, one_mul] at loc
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hij
    obtain ⟨P,Q,R,T⟩ := loc i hi
    obtain ⟨P',Q',R',T'⟩ := loc j hj
    have coord {u v c : ℝ} (hu : c ≤ u) (hu' : u < c+h)
        (hv : c ≤ v) (hv' : v < c+h) : (u-v)^2 ≤ h^2 := by
      have H : 0 ≤ (h-(u-v))*(h+(u-v)) := mul_nonneg (by linarith) (by linarith)
      nlinarith only [H]
    linarith only [sep i hi j hj hij, lo (w i) (w j),
      coord P Q P' Q', coord R T R' T']
  | succ t ih =>
    let s := (m : ℝ)^t*h
    have hs : 0 < s := by dsimp [s]; positivity
    have H : (m : ℝ)^(t+1)*h = (m : ℝ)*s := by dsimp [s]; rw [pow_succ]; ring
    let x0 (j : Fin m) := a + (j.val : ℝ)*s
    let y0 (j : Fin m) := b + (j.val : ℝ)*s
    obtain ⟨j, hgap⟩ := gap a b s hs
    let z : Fin m := ⟨0, hm⟩
    let C : Finset (Fin m × Fin m) := Finset.univ.erase (j,z)
    let B (c : Fin m × Fin m) := A.filter
      (fun i => Cell p q (x0 c.1) (y0 c.2) s (w i))
    have cnt : C.card = m*m-1 := by simp [C, Finset.card_erase_of_mem]
    have sub : A ⊆ C.biUnion B := by
      intro i hi
      have hl := loc i hi
      rw [H] at hl
      obtain ⟨P,Q,R,T⟩ := hl
      obtain ⟨u, hu, hu'⟩ := slab m P Q
      obtain ⟨v, hv, hv'⟩ := slab m R T
      have hne : (u,v) ≠ (j,z) := by
        intro he
        have e₁ : u = j := congrArg Prod.fst he
        have e₂ : v = z := congrArg Prod.snd he
        subst u
        subst v
        exact hgap ⟨w i, hu, hu', by simpa [z] using hv, by simpa [z] using hv'⟩
      exact Finset.mem_biUnion.mpr ⟨(u,v),
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        Finset.mem_filter.mpr ⟨hi, hu, hu', hv, hv'⟩⟩
    have hc (c : Fin m × Fin m) : (B c).card ≤ (m*m-1)^t :=
      ih (x0 c.1) (y0 c.2) (B c) (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi j hj hne => sep i (Finset.mem_filter.mp hi).1
          j (Finset.mem_filter.mp hj).1 hne)
    calc
      A.card ≤ (C.biUnion B).card := Finset.card_le_card sub
      _ ≤ ∑ c ∈ C, (B c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, (m*m-1)^t := Finset.sum_le_sum (fun c _ => hc c)
      _ = (m*m-1)^(t+1) := by simp [cnt, pow_succ, Nat.mul_comm]

private theorem first_passage {X : Type*} [PseudoMetricSpace X] (w : ℕ → X)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ)
    (step : ∀ i < n, dist (w (i+1)) (w i) ≤ r)
    (reach : s ≤ dist (w n) (w 0)) :
    ∃ x : X, s ≤ dist x (w 0) ∧ dist x (w 0) ≤ s+r := by
  induction n with
  | zero => exact ⟨w 0, reach, by simpa using add_nonneg hs hr⟩
  | succ n ih =>
    by_cases H : s ≤ dist (w n) (w 0)
    · exact ih (fun i hi => step i (Nat.lt_succ_of_lt hi)) H
    · refine ⟨w (n+1), reach, ?_⟩
      linarith only [lt_of_not_ge H, dist_triangle (w (n+1)) (w n) (w 0),
        step n (Nat.lt_succ_self n)]

private theorem coord_bound {s z : ℝ} (hs : 0 < s) (hz : 4*z^2 < s^2) :
    -(s/2) < z ∧ z < s/2 := by
  constructor
  · by_contra! hn
    have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2)
      (show s/2 ≤ -z by linarith only [hn]) 2
    nlinarith only [T,hz]
  · by_contra! hn
    have T := pow_le_pow_left₀ (by positivity : 0 ≤ s/2) hn 2
    nlinarith only [T,hz]

theorem chain_barrier {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y)
    (m : ℕ) (hm : 0 < m)
    (gap : ∀ a b h : ℝ, 0 < h →
      ∃ j : Fin m, ¬ ∃ x, Cell p q (a+(j.val : ℝ)*h) b h x)
    (t K : ℕ) (hK : K = (m*m-1)^t)
    (fit : 4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2)
    (w : ℕ → X) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (step : ∀ i < n, dist (w (i+1)) (w i) ≤ h^2) :
    dist (w n) (w 0) < 4*(K : ℝ)*h^2 := by
  classical
  by_contra! H
  have hit (j : Fin (K+1)) : ∃ x : X,
      4*(j.val : ℝ)*h^2 ≤ dist x (w 0) ∧
        dist x (w 0) ≤ 4*(j.val : ℝ)*h^2 + h^2 := by
    have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    apply first_passage w (sq_nonneg h) (by positivity) n step
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 4)) (sq_nonneg h)) H
  choose v lb ub using hit
  let s := (m : ℝ)^t*h
  have hs : 0 < s := by dsimp [s]; positivity
  have box (j : Fin (K+1)) : Cell p q (p (w 0)-s/2) (q (w 0)-s/2) s (v j) := by
    have hj : (j.val : ℝ) ≤ K := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    have D : dist (v j) (w 0) ≤ (4*(K : ℝ)+1)*h^2 := by
      have T := mul_le_mul_of_nonneg_right hj (sq_nonneg h)
      linarith only [T, ub j]
    have E := (hi (v j) (w 0)).trans (mul_le_mul_of_nonneg_left D hL)
    have F := mul_lt_mul_of_pos_right fit (sq_pos_of_pos hh)
    have P := coord_bound (z := p (v j)-p (w 0)) hs (by
      dsimp [s]; nlinarith only [F,E,sq_nonneg (q (v j)-q (w 0))])
    have Q := coord_bound (z := q (v j)-q (w 0)) hs (by
      dsimp [s]; nlinarith only [F,E,sq_nonneg (p (v j)-p (w 0))])
    exact ⟨by linarith only [P.1], by linarith only [P.2],
      by linarith only [Q.1], by linarith only [Q.2]⟩
  have forward (i j : Fin (K+1)) (hij : i < j) : 2*h^2 < dist (v i) (v j) := by
    have hij' : (i.val : ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from hij)
    have T := mul_le_mul_of_nonneg_right hij' (sq_nonneg h)
    have U := dist_triangle (v j) (v i) (w 0)
    rw [dist_comm (v j) (v i)] at U
    nlinarith only [T, U, ub i, lb j, sq_pos_of_pos hh]
  have pack := grid_packing p q lo m hm gap v h hh t _ _ Finset.univ
    (fun j _ => box j) (fun i _ j _ hij => by
      rcases lt_or_gt_of_ne hij with h' | h'
      · exact forward i j h'
      · rw [dist_comm]; exact forward j i h')
  simpa [← hK] using pack

private theorem scale_surplus (m : ℕ) (hm : 2 ≤ m) (M : ℝ) :
    ∃ t K : ℕ, K = (m*m-1)^t ∧ 1 ≤ K ∧ M*(K : ℝ) < ((m : ℝ)^t)^2 := by
  let b := m*m-1
  have large : 1 < m*m := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul hm hm)
  have hb : 0 < b := by dsimp [b]; omega
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have he : (b : ℝ)+1 = (m : ℝ)^2 := by
    rw [sq]
    exact_mod_cast (show b+1 = m*m by dsimp [b]; omega)
  have base : 1 < (m : ℝ)^2 / (b : ℝ) :=
    (lt_div_iff₀ hb').mpr (by linarith only [he])
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M base
  rw [div_pow] at ht
  have H := (lt_div_iff₀ (pow_pos hb' t)).mp ht
  refine ⟨t, b^t, rfl, pow_pos hb t, ?_⟩
  simpa only [Nat.cast_pow, ← pow_mul, Nat.mul_comm 2 t] using H

def chainClasses (X : Type*) [PseudoMetricSpace X] (r : ℝ) : Setoid X where
  r x y := Relation.ReflTransGen (fun u v : X => dist v u ≤ r) x y ∧
    Relation.ReflTransGen (fun u v : X => dist v u ≤ r) y x
  iseqv := ⟨fun _ => ⟨.refl, .refl⟩, fun h => ⟨h.2,h.1⟩,
    fun h g => ⟨h.1.trans g.1, g.2.trans h.2⟩⟩

private theorem chainClasses_near {X : Type*} [PseudoMetricSpace X] (r : ℝ)
    (x y : X) (H : dist x y ≤ r) : (chainClasses X r).r x y :=
  ⟨.single (by rwa [dist_comm y x]), .single H⟩

private theorem chain_rep {X : Type*} [PseudoMetricSpace X] {r : ℝ} {x y : X}
    (H : Relation.ReflTransGen (fun u v : X => dist v u ≤ r) x y) :
    ∃ (n : ℕ) (w : ℕ → X), w 0 = x ∧ w n = y ∧
      ∀ i < n, dist (w (i+1)) (w i) ≤ r := by
  induction H with
  | refl => exact ⟨0, fun _ => x, rfl, rfl, by simp⟩
  | @tail y z _ hz ih =>
    obtain ⟨n,w,h0,hn,step⟩ := ih
    refine ⟨n+1, fun i => if i ≤ n then w i else z, by simp [h0], by simp, ?_⟩
    intro i hi
    by_cases hj : i < n
    · simpa only [if_pos (show i+1 ≤ n from hj), if_pos hj.le] using step i hj
    · have he : i = n := by omega
      subst i
      simpa [hn] using hz

theorem planar_scale_parameters {X : Type*} [PseudoMetricSpace X]
    (p q : X → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y) :
    ∃ (C B : ℝ) (N : ℕ), 0 < C ∧ 1 < B ∧ 2*(N : ℝ) ≤ B ∧
      (∀ r > 0, ∀ x y, (chainClasses X r).r x y → dist x y ≤ C*r) ∧
      (∀ r > 0, ∀ k : ℕ, ∀ v : Fin k → X,
        (∀ i j, dist (v i) (v j) ≤ C*(B*r)) →
        (∀ i j, i ≠ j → r < dist (v i) (v j)) → k ≤ N) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_ge (5*L+2)
  let m := n+2+1
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hm0 : 0 < m := by omega
  have hn' : 5*L+2 ≤ ((n+2 : ℕ) : ℝ) := by push_cast; linarith only [hn]
  have gap := row_has_gap p q L hL lo hi (n+2) hn'
  obtain ⟨t,K,hK,hK1,fit⟩ := scale_surplus m hm (20*L)
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have fit' : 4*L*(4*(K : ℝ)+1) < ((m : ℝ)^t)^2 := by
    nlinarith only [fit, mul_nonneg hL (sub_nonneg.mpr hk)]
  let C := 4*(K : ℝ)
  have hC : 0 < C := by dsimp [C]; linarith only [hk]
  obtain ⟨u,N,hN,hN1,wide⟩ := scale_surplus m hm (16*L*C)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  let B := 2*(N : ℝ)
  refine ⟨C,B,N,hC,by dsimp [B]; linarith only [hN'],le_rfl,?_,?_⟩
  · intro r hr x y he
    obtain ⟨l,w,h0,hl,steps⟩ := chain_rep he.1
    have hs := Real.sq_sqrt hr.le
    have H := chain_barrier p q L hL lo hi m hm0 gap t K hK fit'
      w (Real.sqrt r) (Real.sqrt_pos.mpr hr) l
      (fun i hi' => by rw [hs]; exact steps i hi')
    rw [hs,hl,h0,dist_comm y x] at H
    exact H.le
  · intro r hr k v hd sep
    by_cases hk0 : k = 0
    · simp [hk0]
    let o := v ⟨0,Nat.pos_of_ne_zero hk0⟩
    let h := Real.sqrt (r/2)
    have hh : 0 < h := Real.sqrt_pos.mpr (by positivity)
    have hh2 : h^2 = r/2 := Real.sq_sqrt (by positivity)
    let s := (m : ℝ)^u*h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
    have hs : 0 < s := by dsimp [s]; positivity
    have width : 4*L*(C*(B*r)) < s^2 := by
      have W := mul_lt_mul_of_pos_right wide hr
      dsimp [s,B]
      rw [mul_pow, hh2]
      nlinarith only [W]
    have box (i : Fin k) : Cell p q (p o-s/2) (q o-s/2) s (v i) := by
      have E := (hi (v i) o).trans (mul_le_mul_of_nonneg_left (hd i ⟨0,_⟩) hL)
      have P := coord_bound (z := p (v i)-p o) hs (by
        nlinarith only [E,width,sq_nonneg (q (v i)-q o)])
      have Q := coord_bound (z := q (v i)-q o) hs (by
        nlinarith only [E,width,sq_nonneg (p (v i)-p o)])
      exact ⟨by linarith only [P.1], by linarith only [P.2],
        by linarith only [Q.1], by linarith only [Q.2]⟩
    have pack := grid_packing p q lo m hm0 gap v h hh u (p o-s/2) (q o-s/2)
      Finset.univ (fun i _ => box i) (fun i _ j _ hij => by
        rw [hh2]; linarith only [sep i j hij])
    simpa only [Finset.card_univ, Fintype.card_fin, ← hN] using pack

theorem scalar_chart_at_scale {X : Type*} [MetricSpace X]
    (E : ℝ → Setoid X) (C B : ℝ) (N : ℕ)
    (hC : 0 < C) (hB : 0 < B) (room : 2*(N : ℝ) ≤ B)
    (near : ∀ r > 0, ∀ x y, dist x y ≤ r → (E r).r x y)
    (diam : ∀ r > 0, ∀ x y, (E r).r x y → dist x y ≤ C*r)
    (pack : ∀ r > 0, ∀ k : ℕ, ∀ v : Fin k → X,
      (∀ i j, dist (v i) (v j) ≤ C*(B*r)) →
      (∀ i j, i ≠ j → r < dist (v i) (v j)) → k ≤ N)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (A : Finset X)
    (tiny : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y)
    (size : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) :
    ∃ f : X → ℝ,
      (∀ x ∈ A, 0 ≤ f x ∧ f x ≤ B^n*s) ∧
      ∀ x ∈ A, ∀ y ∈ A,
        dist x y ≤ C*B*|f x-f y| ∧ |f x-f y| ≤ B*dist x y := by
  classical
  induction n generalizing A with
  | zero =>
    simp only [pow_zero, one_mul] at size ⊢
    refine ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hs.le⟩, ?_⟩
    intro x hx y hy
    have e : x = y := by
      by_contra hn
      exact (not_lt_of_ge (size x hx y hy)) (tiny x hx y hy hn)
    simp [e]
  | succ n ih =>
    let r := B^n*s
    have hr : 0 < r := by dsimp [r]; positivity
    have scale : B^(n+1)*s = B*r := by dsimp [r]; rw [pow_succ]; ring
    rw [scale] at size ⊢
    let Q := Quotient (E r)
    let c : X → Q := fun x => Quotient.mk (E r) x
    let I := A.image c
    let label := Fintype.equivFin I
    have get (i : I) : ∃ x ∈ A, c x = i.val := Finset.mem_image.mp i.property
    choose v hv hcv using get
    have neq (i j : I) (hn : i ≠ j) : r < dist (v i) (v j) := by
      by_contra! h
      have eqc : c (v i) = c (v j) := Quotient.sound (near r hr _ _ h)
      exact hn (Subtype.ext ((hcv i).symm.trans (eqc.trans (hcv j))))
    have card : Fintype.card I ≤ N := by
      apply pack r hr _ (fun j => v (label.symm j))
      · intro i j
        exact size _ (hv _) _ (hv _)
      · intro i j h
        exact neq _ _ (fun e => h (label.symm.injective e))
    let part (i : I) := A.filter (fun x => c x = i.val)
    have sub (i : I) {x : X} (hx : x ∈ part i) : x ∈ A := (Finset.mem_filter.mp hx).1
    have localSize (i : I) : ∀ x ∈ part i, ∀ y ∈ part i, dist x y ≤ C*(B^n*s) := by
      intro x hx y hy
      apply diam r hr
      have H : c x = c y :=
        (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      exact Quotient.exact H
    have localChart (i : I) := ih (part i)
      (fun x hx y hy => tiny x (sub i hx) y (sub i hy)) (localSize i)
    choose g bounds lip using localChart
    let idx (x : X) (hx : x ∈ A) : I := ⟨c x, Finset.mem_image_of_mem c hx⟩
    have mem (x : X) (hx : x ∈ A) : x ∈ part (idx x hx) :=
      Finset.mem_filter.mpr ⟨hx, rfl⟩
    let off (i : I) := 2*((label i).val : ℝ)*r
    let f (x : X) := if hx : x ∈ A then off (idx x hx) + g (idx x hx) x else 0
    have val (x : X) (hx : x ∈ A) : f x = off (idx x hx) + g (idx x hx) x := by
      simp only [f, dif_pos hx]
    have rangeF (x : X) (hx : x ∈ A) : 0 ≤ f x ∧ f x ≤ B*r := by
      let i := idx x hx
      obtain ⟨l,u⟩ := bounds i x (mem x hx)
      have ilt : (label i).val + 1 ≤ N := (label i).isLt.trans_le card
      have ir : ((label i).val : ℝ)+1 ≤ N := by exact_mod_cast ilt
      have T := mul_le_mul_of_nonneg_right ir hr.le
      have U := mul_le_mul_of_nonneg_right room hr.le
      rw [val x hx]
      change 0 ≤ 2*((label i).val : ℝ)*r + g i x ∧
        2*((label i).val : ℝ)*r + g i x ≤ B*r
      change g i x ≤ r at u
      constructor
      · positivity
      · linarith only [T,U,u,hr]
    refine ⟨f, rangeF, ?_⟩
    intro x hx y hy
    let i := idx x hx
    let j := idx y hy
    have vx : f x = off i + g i x := val x hx
    have vy : f y = off j + g j y := val y hy
    by_cases eq : i = j
    · have hmy : y ∈ part i := eq.symm ▸ mem y hy
      rw [vx, vy, ← eq, add_sub_add_left_eq_sub]
      exact lip i x (mem x hx) y hmy
    have sep : r < dist x y := by
      by_contra! hn
      exact eq (Subtype.ext (Quotient.sound (near r hr _ _ hn)))
    have spread (i j : I) (x y : X) (hx : x ∈ part i) (hy : y ∈ part j)
        (lt : label i < label j) : r ≤ (off j + g j y) - (off i + g i x) := by
      have H : ((label i).val : ℝ)+1 ≤ (label j).val := by
        exact_mod_cast (show (label i).val+1 ≤ (label j).val from lt)
      have T := mul_le_mul_of_nonneg_right H hr.le
      have U : g i x ≤ r := (bounds i x hx).2
      have V := (bounds j y hy).1
      dsimp [off]
      linarith only [T,U,V]
    have lower : r ≤ |f x-f y| := by
      rcases lt_or_gt_of_ne (fun he => eq (label.injective he)) with H | H
      · have T := spread i j x y (mem x hx) (mem y hy) H
        rw [vx,vy]
        linarith only [T, neg_abs_le ((off i + g i x)-(off j + g j y))]
      · have T := spread j i y x (mem y hy) (mem x hx) H
        rw [vx,vy]
        exact T.trans (le_abs_self _)
    have upper : |f x-f y| ≤ B*r := by
      have ⟨lx,ux⟩ := rangeF x hx
      have ⟨ly,uy⟩ := rangeF y hy
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨(size x hx y hy).trans ?_, upper.trans (mul_le_mul_of_nonneg_left sep.le hB.le)⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left lower (mul_nonneg hC.le hB.le)

private theorem finite_window {X : Type*} [MetricSpace X] (A : Finset X)
    {C B : ℝ} (hC : 0 < C) (hB : 1 < B) :
    ∃ s : ℝ, 0 < s ∧ ∃ n : ℕ,
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → C*s < dist x y) ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ C*(B^n*s)) := by
  classical
  have bounds (T : Finset (X × X)) : ∃ l : ℝ, 0 < l ∧ ∃ u : ℝ,
      ∀ z ∈ T, (z.1 ≠ z.2 → l ≤ dist z.1 z.2) ∧ dist z.1 z.2 ≤ u := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, 0, by simp⟩
    | insert z T hz ih =>
      obtain ⟨l, hl, u, H⟩ := ih
      let d := dist z.1 z.2
      let l' := if z.1 = z.2 then l else min l d
      have hl' : 0 < l' := by
        by_cases e : z.1 = z.2
        · simpa only [l', if_pos e] using hl
        · simpa only [l', if_neg e] using lt_min hl (dist_pos.mpr e)
      have small : l' ≤ l := by by_cases e : z.1 = z.2 <;> simp [l',e]
      refine ⟨l', hl', max d u, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with he | he
      · subst w
        refine ⟨fun h => ?_, le_max_left ..⟩
        simp [l',h,d]
      · exact ⟨fun h => small.trans ((H w he).1 h), (H w he).2.trans (le_max_right ..)⟩
  obtain ⟨l, hl, u, H⟩ := bounds (A.product A)
  let s := l/(2*C)
  have hs : 0 < s := by dsimp [s]; positivity
  have hCs : C*s = l/2 := by dsimp [s]; field_simp [hC.ne'] <;> ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (u/(C*s)) hB
  have upper := (div_lt_iff₀ (mul_pos hC hs)).mp hn
  refine ⟨s,hs,n,?_,?_⟩
  · intro x hx y hy hne
    have h : l ≤ dist x y := (H (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).1 hne
    rw [hCs]
    linarith
  · intro x hx y hy
    calc
      dist x y ≤ u := (H (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)).2
      _ ≤ C*(B^n*s) := by linarith only [upper]

theorem scalar_compactness {X : Type*} [PseudoMetricSpace X] (U V : ℝ) (hV : 0 ≤ V)
    (localCharts : ∀ A : Finset X, ∃ g : X → ℝ, ∀ x ∈ A, ∀ y ∈ A,
      dist x y ≤ U*|g x-g y| ∧ |g x-g y| ≤ V*dist x y) :
    ∃ g : X → ℝ, ∀ x y, dist x y ≤ U*|g x-g y| ∧ |g x-g y| ≤ V*dist x y := by
  classical
  by_cases hn : Nonempty X
  case neg => exact ⟨fun _ => 0, fun x => (hn ⟨x⟩).elim⟩
  let o := Classical.choice hn
  let K (x : X) : Set ℝ := Set.Icc (-(V*dist x o)) (V*dist x o)
  letI (x : X) : CompactSpace ↥(K x) := by dsimp [K]; infer_instance
  let Z := (x : X) → ↥(K x)
  let val (f : Z) (x : X) : ℝ := (f x).val
  let good (z : X × X) : Set Z := {f |
    dist z.1 z.2 ≤ U*|val f z.1-val f z.2| ∧
      |val f z.1-val f z.2| ≤ V*dist z.1 z.2}
  have ev (x : X) : Continuous (fun f : Z => val f x) :=
    continuous_subtype_val.comp (continuous_apply x)
  have closed (z : X × X) : IsClosed (good z) := by
    have D := ((ev z.1).sub (ev z.2)).abs
    exact (isClosed_le continuous_const (continuous_const.mul D)).inter
      (isClosed_le D continuous_const)
  have simultaneous (T : Finset (X × X)) : ∃ f : Z, ∀ z ∈ T, f ∈ good z := by
    let A := insert o (T.image Prod.fst ∪ T.image Prod.snd)
    have ho : o ∈ A := Finset.mem_insert_self ..
    obtain ⟨g,H⟩ := localCharts A
    let g' (x : X) := if x ∈ A then g x - g o else 0
    have bd (x : X) : g' x ∈ K x := by
      change -(V*dist x o) ≤ g' x ∧ g' x ≤ V*dist x o
      by_cases hx : x ∈ A
      · simpa only [g',if_pos hx] using abs_le.mp (H x hx o ho).2
      · have h := mul_nonneg hV (dist_nonneg : 0 ≤ dist x o)
        simp only [g',if_neg hx]
        exact ⟨neg_nonpos.mpr h,h⟩
    refine ⟨fun x => ⟨g' x,bd x⟩, ?_⟩
    intro z hz
    have hx : z.1 ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hz))
    have hy : z.2 ∈ A := Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hz))
    have diff : g' z.1 - g' z.2 = g z.1-g z.2 := by
      simp only [g',if_pos hx,if_pos hy] <;> ring
    change dist z.1 z.2 ≤ U*|g' z.1-g' z.2| ∧ |g' z.1-g' z.2| ≤ V*dist z.1 z.2
    rw [diff]
    exact H _ hx _ hy
  have common : ∃ f : Z, ∀ z, f ∈ good z := by
    by_contra he
    have cover : (Set.univ : Set Z) ⊆ ⋃ z, (good z)ᶜ := by
      intro f _
      by_contra h
      apply he
      refine ⟨f, fun z => ?_⟩
      by_contra hz
      exact h (Set.mem_iUnion.mpr ⟨z,hz⟩)
    obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover
      (fun z => (good z)ᶜ) (fun z => (closed z).isOpen_compl) cover
    obtain ⟨f,hf⟩ := simultaneous T
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ f))
    obtain ⟨hzT,hbad⟩ := Set.mem_iUnion.mp hz
    exact hbad (hf z hzT)
  obtain ⟨f,hf⟩ := common
  exact ⟨val f, fun x y => hf (x,y)⟩

theorem planar_squared_chart_line (S : Set RealL2) (p q : S → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (lo : ∀ x y, dist x y ≤ (p x-p y)^2 + (q x-q y)^2)
    (hi : ∀ x y, (p x-p y)^2 + (q x-q y)^2 ≤ L * dist x y) :
    AdmitsBiLipschitzEmbedding S 1 := by
  obtain ⟨C,B,N,hC,hB,room,diam,pack⟩ := planar_scale_parameters p q L hL lo hi
  have hB' : 0 < B := lt_trans zero_lt_one hB
  obtain ⟨g,hg⟩ := scalar_compactness (X := S) (C*B) B hB'.le (by
    intro A
    obtain ⟨s,hs,n,small,big⟩ := finite_window A hC hB
    obtain ⟨f,_,H⟩ := scalar_chart_at_scale (chainClasses S) C B N hC hB' room
      (fun r _ => chainClasses_near r) diam pack s hs n A small big
    exact ⟨f,H⟩)
  let U := C*B
  have hU : 0 < U := mul_pos hC hB'
  let f (x : S) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => g x)
  have he (x y : S) : dist (f x) (f y) = |g x-g y| := by
    simp [EuclideanSpace.dist_eq, f, Real.dist_eq, Real.sqrt_sq_eq_abs]
  refine ⟨f,U⁻¹,inv_pos.mpr hU,max 1 (B*U),le_max_left ..,?_⟩
  intro x y
  rw [he]
  constructor
  · calc
      U⁻¹ * dist x y ≤ U⁻¹ * (U*|g x-g y|) :=
        mul_le_mul_of_nonneg_left (hg x y).1 (inv_nonneg.mpr hU.le)
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hU.ne',one_mul]
  · calc
      |g x-g y| ≤ B*dist x y := (hg x y).2
      _ = (B*U)*U⁻¹*dist x y := by rw [mul_assoc B U, mul_inv_cancel₀ hU.ne', mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) (inv_nonneg.mpr hU.le)) dist_nonneg

end PlanarSquared.Full
```
