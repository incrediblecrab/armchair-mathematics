```lean
namespace SpineAssembly

private def conflict {X : Type*} [PseudoMetricSpace X] (h : X → ℝ) (p q : X) : Prop :=
  h p ≤ 8*h q ∧ h q ≤ 8*h p ∧ dist p q < 20*h p ∧ dist p q < 20*h q

private theorem adaptive_net {X : Type*} [PseudoMetricSpace X] (h : X → ℝ)
    (hh : ∀ x, 0 ≤ h x) (w : ℝ) (hw : 0 ≤ w) (A : Finset X) :
    ∃ N : Finset X, N ⊆ A ∧
      (∀ x ∈ A, ∃ p ∈ N, dist x p ≤ w*h x) ∧
      (∀ p ∈ N, ∀ q ∈ N, p ≠ q → w * min (h p) (h q) ≤ dist p q) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨N, hNA, hcov, hsep⟩ := ih
    by_cases H : ∃ p ∈ N, dist x p < w * min (h x) (h p)
    · refine ⟨N, fun p hp => Finset.mem_insert_of_mem (hNA hp), ?_, hsep⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy'
      · subst y
        obtain ⟨p, hp, hd⟩ := H
        exact ⟨p, hp, hd.le.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hw)⟩
      · exact hcov y hy'
    · have hfar (q : X) (hq : q ∈ N) : w * min (h x) (h q) ≤ dist x q :=
        le_of_not_gt (fun hd => H ⟨q, hq, hd⟩)
      refine ⟨insert x N, ?_, ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · simp [he]
        · exact Finset.mem_insert_of_mem (hNA hy')
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy'
        · subst y
          exact ⟨x, by simp, by simpa using mul_nonneg hw (hh x)⟩
        · obtain ⟨p, hp, hd⟩ := hcov y hy'
          exact ⟨p, Finset.mem_insert_of_mem hp, hd⟩
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with he | hp'
        · subst p
          exact hfar q ((Finset.mem_insert.mp hq).resolve_left hpq.symm)
        · rcases Finset.mem_insert.mp hq with he | hq'
          · subst q
            rw [min_comm, dist_comm]
            exact hfar p hp'
          · exact hsep p hp' q hq' hpq

private theorem color_relation {X : Type*} (R : X → X → Prop)
    (hsym : ∀ x y, R x y → R y x) (B : ℕ) (N : Finset X)
    (cap : ∀ x ∈ N, ∀ T : Finset X, T ⊆ N → (∀ y ∈ T, R y x) → T.card ≤ B) :
    ∃ col : X → ℕ, (∀ p ∈ N, col p < B+1) ∧
      ∀ p ∈ N, ∀ q ∈ N, p ≠ q → R p q → col p ≠ col q := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert x N hx ih =>
    obtain ⟨f, hf, hdiff⟩ := ih (fun y hy T hT hd =>
      cap y (Finset.mem_insert_of_mem hy) T (fun z hz => Finset.mem_insert_of_mem (hT hz)) hd)
    let T := N.filter (fun y => R y x)
    have hc : T.card ≤ B := cap x (by simp) T
      (fun z hz => Finset.mem_insert_of_mem (Finset.mem_filter.mp hz).1)
      (fun z hz => (Finset.mem_filter.mp hz).2)
    have hci : (T.image f).card ≤ T.card := Finset.card_image_le
    have hex : ∃ t ∈ Finset.range (B+1), t ∉ T.image f := by
      by_contra hno
      have hsub : Finset.range (B+1) ⊆ T.image f := by
        intro t ht
        by_contra hnot
        exact hno ⟨t, ht, hnot⟩
      have hc' := Finset.card_le_card hsub
      rw [Finset.card_range] at hc'
      omega
    obtain ⟨t, ht, hnot⟩ := hex
    have fresh (y : X) (hy : y ∈ N) (hd : R y x) : t ≠ f y := by
      intro he
      exact hnot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hd⟩, he.symm⟩)
    refine ⟨fun y => if y = x then t else f y, ?_, ?_⟩
    · intro y hy
      by_cases he : y = x
      · simpa [he] using Finset.mem_range.mp ht
      · simpa [he] using hf y ((Finset.mem_insert.mp hy).resolve_left he)
    · intro p hp q hq hpq hd
      by_cases hpx : p = x
      · subst p
        have hqx : q ≠ x := hpq.symm
        have hq' := (Finset.mem_insert.mp hq).resolve_left hqx
        simpa [hqx] using fresh q hq' (hsym _ _ hd)
      · have hp' := (Finset.mem_insert.mp hp).resolve_left hpx
        by_cases hqx : q = x
        · subst q
          simpa [hpx] using (fresh p hp' hd).symm
        · have hq' := (Finset.mem_insert.mp hq).resolve_left hqx
          simpa [hpx, hqx] using hdiff p hp' q hq' hpq hd

private theorem colored_sites {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (A : Finset S) (hA : ∀ x ∈ A, 0 < h x)
    (w : ℝ) (hw : 0 < w) (n : ℕ) (hn : 320 ≤ (2 : ℝ)^n * w) :
    ∃ (N : Finset S) (col : S → ℕ), N ⊆ A ∧
      (∀ x ∈ A, ∃ p ∈ N, dist x p ≤ w*h x) ∧
      (∀ p ∈ N, col p < b^n+1) ∧
      ∀ p ∈ N, ∀ q ∈ N, col p = col q → conflict h p q → p = q := by
  obtain ⟨N, hNA, hcov, hsep⟩ := adaptive_net h hh w hw.le A
  have cap (x : S) (hx : x ∈ N) (T : Finset S) (hT : T ⊆ N)
      (hd : ∀ y ∈ T, conflict h y x) : T.card ≤ b^n := by
    have hpos := hA x (hNA hx)
    apply prism_pack_labels hb (fun z : S => z) (w*h x/16) (by positivity) n x T
    · intro p hp
      exact (hd p hp).2.2.2.trans_le (by
        linarith only [mul_le_mul_of_nonneg_right hn hpos.le])
    · intro p hp q hq hpq
      have lo : h x / 8 ≤ min (h p) (h q) :=
        le_min (by linarith only [(hd p hp).2.1]) (by linarith only [(hd q hq).2.1])
      have J := mul_le_mul_of_nonneg_left lo hw.le
      change 2*(w*h x/16) ≤ dist p q
      linarith only [J, hsep p (hT hp) q (hT hq) hpq]
  have symm (p q : S) (H : conflict h p q) : conflict h q p := by
    obtain ⟨a, b', c, d⟩ := H
    exact ⟨b', a, by rwa [dist_comm], by rwa [dist_comm]⟩
  obtain ⟨col, hc, hdiff⟩ := color_relation (conflict h) symm (b^n) N cap
  refine ⟨N, col, hNA, hcov, hc, ?_⟩
  intro p hp q hq he H
  by_contra hpq
  exact hdiff p hp q hq hpq H he

private noncomputable def peaks {X : Type*} [PseudoMetricSpace X]
    (w : ℝ) (h : X → ℝ) : List X → X → ℝ
  | [], _ => 0
  | p :: ps, x => max (4*w*h p - dist x p) (peaks w h ps x)

private theorem peaks_move {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (x y : X) :
    peaks w h ps x ≤ peaks w h ps y + dist x y := by
  induction ps with
  | nil => simp [peaks]
  | cons p ps ih =>
    simp only [peaks]
    apply max_le
    · have ht := dist_triangle y x p
      rw [dist_comm y x] at ht
      linarith only [ht, le_max_left (4*w*h p - dist y p) (peaks w h ps y)]
    · linarith only [ih, le_max_right (4*w*h p - dist y p) (peaks w h ps y)]

private theorem peaks_ge {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (p : X) (hp : p ∈ ps) (x : X) :
    4*w*h p - dist x p ≤ peaks w h ps x := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      exact le_max_left ..
    · exact (ih hm).trans (le_max_right ..)

private theorem peaks_zero {X : Type*} [PseudoMetricSpace X] (w : ℝ)
    (h : X → ℝ) (ps : List X) (y : X) (hout : ∀ q ∈ ps, 4*w*h q ≤ dist y q) :
    peaks w h ps y = 0 := by
  induction ps with
  | nil => rfl
  | cons q ps ih =>
    have hz := hout q (by simp)
    have ht := ih (fun p hm => hout p (List.mem_cons_of_mem _ hm))
    rw [peaks, ht, max_eq_right (sub_nonpos.mpr hz)]

theorem finite_detector {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (h : S → ℝ) (hh : ∀ x, 0 ≤ h x) (hlip : ∀ x y, h x - h y ≤ 2 * dist x y)
    (w : ℝ) (hw : 0 < w) (hsmall : w ≤ 1/32) (n : ℕ)
    (hn : 320 ≤ (2 : ℝ)^n * w) :
    ∃ u : S → Fin (b^n+1) → ℝ, (∀ x y j, dist (u x j) (u y j) ≤ dist x y) ∧
      ∀ x y, 0 < h x → h y ≤ h x → h x ≤ 2*h y →
        16*w*h x ≤ dist x y → dist x y ≤ 4*h x →
        ∃ j, w * dist x y ≤ 2 * dist (u x j) (u y j) := by
  classical
  let A := Finset.univ.filter (fun x : S => 0 < h x)
  have hA (x : S) (hx : x ∈ A) : 0 < h x := (Finset.mem_filter.mp hx).2
  obtain ⟨N, col, sub, cover, range_col, color⟩ := colored_sites hb h hh A hA w hw n hn
  let sites (t : Fin (b^n+1)) := (N.filter (fun p => col p = t.val)).toList
  have mem (q : S) (t : Fin (b^n+1)) : q ∈ sites t ↔ q ∈ N ∧ col q = t.val := by
    simp [sites]
  let u (x : S) (t : Fin (b^n+1)) := peaks w h (sites t) x
  refine ⟨u, ?_, ?_⟩
  · intro x y t
    rw [Real.dist_eq]
    have H := peaks_move w h (sites t) x y
    have K := peaks_move w h (sites t) y x
    rw [dist_comm y x] at K
    change |peaks w h (sites t) x - peaks w h (sites t) y| ≤ dist x y
    exact abs_le.mpr ⟨by linarith only [K], by linarith only [H]⟩
  intro x y hx hy hcomp hdlo hdhi
  obtain ⟨p, hp, hnear⟩ := cover x (by simp [A, hx])
  let t : Fin (b^n+1) := ⟨col p, range_col p hp⟩
  have hpt : p ∈ sites t := (mem p t).mpr ⟨hp, rfl⟩
  have wx := mul_le_mul_of_nonneg_right hsmall hx.le
  have hpup := hlip p x
  rw [dist_comm p x] at hpup
  have pl : 3*h x/4 ≤ h p := by linarith only [hlip x p, hnear, wx, hx]
  have pu : h p ≤ 2*h x := by linarith only [hpup, hnear, wx, hx]
  have zeroY : u y t = 0 := by
    apply peaks_zero
    intro q hqt
    obtain ⟨hq, hcol⟩ := (mem q t).mp hqt
    have qp := hA q (sub hq)
    have wq := mul_le_mul_of_nonneg_right hsmall qp.le
    by_contra! close
    have hqy := hlip q y
    rw [dist_comm q y] at hqy
    have ql : h x ≤ 3*h q := by linarith only [hlip y q, close, wq, hcomp, qp]
    have qu : h q ≤ 2*h x := by linarith only [hqy, close, wq, hy, hx]
    have tri := dist_triangle p x q
    rw [dist_comm p x] at tri
    have dpq : dist p q ≤ 5*h x := by
      linarith only [tri, dist_triangle x y q, hnear, wx, hdhi, close, wq, qu, hx]
    have epq : p = q := color p hp q hq hcol.symm
      ⟨by linarith only [pu, ql, hx], by linarith only [qu, pl, hx],
       by linarith only [dpq, pl, hx], by linarith only [dpq, ql, hx]⟩
    subst q
    have ht := dist_triangle x p y
    rw [dist_comm p y] at ht
    linarith only [ht, hnear, close, hdlo, mul_le_mul_of_nonneg_left pu hw.le,
      mul_pos hw hx]
  have large := peaks_ge w h (sites t) p hpt x
  change 4*w*h p - dist x p ≤ u x t at large
  refine ⟨t, ?_⟩
  rw [Real.dist_eq, zeroY, sub_zero]
  linarith only [le_abs_self (u x t), large, hnear,
    mul_le_mul_of_nonneg_left pl hw.le, mul_le_mul_of_nonneg_left hdhi hw.le]

noncomputable def height {E : Type*} [PseudoMetricSpace E] {S : Set E}
    (π : S → E) (x : S) : ℝ := dist (x : E) (π x)

noncomputable def residual {E V I : Type*} [Sub V] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (x : S) : V :=
  F (i x) x - F (i x) (π x)

private theorem four_vectors {V : Type*} [NormedAddCommGroup V] (a b c d : V) :
    dist (a-b) (c-d) ≤ dist a c + dist b d ∧
    dist a c ≤ dist (a-b) (c-d) + dist b d := by
  simp only [dist_eq_norm]
  constructor
  · calc
      _ = ‖(a-c) - (b-d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_sub_le ..
  · calc
      _ = ‖((a-b)-(c-d)) + (b-d)‖ := by congr 1 <;> abel
      _ ≤ _ := norm_add_le ..

theorem own_extension_bounds {E V I : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup V] {S : Set E}
    (π : S → E) (i : S → I) (F : I → E → V) (C D : ℝ)
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hp : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hext : ∀ j u v, dist (F j u) (F j v) ≤ D * dist u v)
    (hchart : ∀ x y : S, i x = i y → dist x y ≤ dist (F (i x) x) (F (i x) y))
    (hsep : ∀ x y, i x ≠ i y → max (height π x) (height π y) ≤ C * dist x y) :
    (∀ x y, height π x - height π y ≤ 2 * dist x y) ∧
    (∀ x y, dist x y ≤ height π x + dist (π x) (π y) + height π y) ∧
    (∀ x, ‖residual π i F x‖ ≤ D * height π x) ∧
    (∀ x y, i x = i y → dist x y ≤
      dist (residual π i F x) (residual π i F y) + D * dist (π x) (π y)) ∧
    (∀ x y, dist (residual π i F x) (residual π i F y) ≤ 2*D*C * dist x y) := by
  have size (x : S) : ‖residual π i F x‖ ≤ D * height π x := by
    simpa only [residual, height, dist_eq_norm] using hext (i x) (x : E) (π x)
  have same (x y : S) (he : i x = i y) :
      dist (residual π i F x) (residual π i F y) ≤
          dist (F (i x) x) (F (i x) y) + dist (F (i x) (π x)) (F (i x) (π y)) ∧
      dist (F (i x) x) (F (i x) y) ≤
          dist (residual π i F x) (residual π i F y) + dist (F (i x) (π x)) (F (i x) (π y)) := by
    simpa only [residual, ← he] using
      four_vectors (F (i x) x) (F (i x) (π x)) (F (i x) y) (F (i x) (π y))
  refine ⟨?_, ?_, size, ?_, ?_⟩
  · intro x y
    have H := dist_triangle (x : E) (y : E) (π x)
    have J := dist_triangle (y : E) (π y) (π x)
    rw [dist_comm (π y) (π x)] at J
    change dist (x : E) (π x) - dist (y : E) (π y) ≤ 2 * dist (x : E) (y : E)
    have K : dist (π x) (π y) ≤ dist (x : E) (y : E) := hp x y
    linarith
  · intro x y
    have H := dist_triangle (x : E) (π x) (y : E)
    have J := dist_triangle (π x) (π y) (y : E)
    rw [dist_comm (π y) (y : E)] at J
    change dist (x : E) (y : E) ≤ dist (x : E) (π x) + dist (π x) (π y) + dist (y : E) (π y)
    linarith
  · intro x y he
    exact (hchart x y he).trans (((same x y he).2).trans
      (add_le_add (le_refl _) (hext (i x) (π x) (π y))))
  · intro x y
    by_cases he : i x = i y
    · have H : dist (F (i x) (x : E)) (F (i x) (y : E)) ≤ D * dist x y :=
        hext (i x) x y
      have K := (hext (i x) (π x) (π y)).trans (mul_le_mul_of_nonneg_left (hp x y) hD)
      have J := mul_le_mul_of_nonneg_right hC (mul_nonneg hD (dist_nonneg : 0 ≤ dist x y))
      nlinarith only [(same x y he).1, H, K, J]
    · have H := hsep x y he
      have A := mul_le_mul_of_nonneg_left ((le_max_left ..).trans H) hD
      have B := mul_le_mul_of_nonneg_left ((le_max_right ..).trans H) hD
      have J : dist (residual π i F x) (residual π i F y) ≤
          ‖residual π i F x‖ + ‖residual π i F y‖ := by
        rw [dist_eq_norm]
        exact norm_sub_le ..
      nlinarith only [A, B, J, size x, size y]

private theorem eucl_sq {J : Type*} [Fintype J] (x y : EuclideanSpace ℝ J) :
    dist x y ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem unsquare {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hn
  have hp : 0 < x+y := by linarith
  nlinarith only [h, mul_pos (sub_pos.mpr hn) hp]

set_option maxHeartbeats 1600000 in
theorem finite_spine_chart {S : Set RealL2} [Fintype S] {b n m k : ℕ} {I : Type*}
    (hb : DoublingAtMost S b) (π : S → RealL2) (i : S → I)
    (s : S → EuclideanSpace ℝ (Fin m)) (F : I → RealL2 → EuclideanSpace ℝ (Fin k))
    (C D K : ℝ) (hC : 2 ≤ C) (hD : 0 ≤ D) (hn : 5120*C ≤ (2:ℝ)^n)
    (hp : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hs : ∀ x y, dist (π x) (π y) ≤ dist (s x) (s y) ∧ dist (s x) (s y) ≤ K * dist x y)
    (hext : ∀ j u v, dist (F j u) (F j v) ≤ D * dist u v)
    (hchart : ∀ x y : S, i x = i y → dist x y ≤ dist (F (i x) x) (F (i x) y))
    (hsep : ∀ x y, i x ≠ i y → max (height π x) (height π y) ≤ C * dist x y) :
    ∃ f : S → EuclideanSpace ℝ (Fin (m+(k+(1+(b^n+1))))), ∀ x y,
      dist x y ≤ max (D+1) (32*C) * dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.sqrt (K^2+(2*D*C)^2+4+((b^n+1 : ℕ) : ℝ)) * dist x y := by
  classical
  let h := height π
  let g := residual π i F
  have cp : 0 < C := by linarith
  have den : 0 < 16*C := by positivity
  let w : ℝ := 1/(16*C)
  have hw : 0 < w := div_pos one_pos den
  have wsmall : w ≤ 1/32 :=
    (div_le_div_iff₀ den (by norm_num : (0:ℝ) < 32)).mpr (by linarith only [hC])
  have wc : w*(16*C) = 1 := div_mul_cancel₀ 1 den.ne'
  have pack : 320 ≤ (2:ℝ)^n*w := by
    change 320 ≤ (2:ℝ)^n*(1/(16*C))
    rw [mul_one_div]
    exact (le_div_iff₀ den).mpr (by linarith only [hn])
  obtain ⟨hmove, path, _, same, gup⟩ := own_extension_bounds π i F C D
    (by linarith only [hC]) hD hp hext hchart hsep
  obtain ⟨u, hu, detect⟩ := finite_detector hb h (fun _ => dist_nonneg)
    hmove w hw wsmall n pack
  let B : ℕ := b^n+1
  let J := Fin m ⊕ (Fin k ⊕ (Unit ⊕ Fin B))
  have card : Fintype.card J = m+(k+(1+B)) := by simp [J]
  let e : Fin (m+(k+(1+B))) ≃ J := (finCongr card.symm).trans (Fintype.equivFin J).symm
  let v (x : S) : J → ℝ := Sum.elim (fun j => s x j)
    (Sum.elim (fun j => g x j) (Sum.elim (fun _ => h x) (u x)))
  let f (x : S) : EuclideanSpace ℝ (Fin (m+(k+(1+B)))) :=
    WithLp.toLp 2 (fun j => v x (e j))
  have energy (x y : S) :
      dist (f x) (f y)^2 = dist (s x) (s y)^2 +
        (dist (g x) (g y)^2 + ((h x - h y)^2 + ∑ j, dist (u x j) (u y j)^2)) := by
    calc
      dist (f x) (f y)^2 = ∑ j, dist (v x (e j)) (v y (e j))^2 := eucl_sq (f x) (f y)
      _ = ∑ j : J, dist (v x j) (v y j)^2 :=
        e.sum_comp (fun j => dist (v x j) (v y j)^2)
      _ = _ := by simp [v, J, Fintype.sum_sum_type, eucl_sq, Real.dist_eq, sq_abs]
  let T : ℝ := max (D+1) (32*C)
  have hTD : D+1 ≤ T := le_max_left .. 
  have hTC : 32*C ≤ T := le_max_right ..
  have hT8 : 8 ≤ T := by linarith only [hTC, hC]
  have ordered (x y : S) (hxy : h y ≤ h x) : dist x y ≤ T * dist (f x) (f y) := by
    have eng := energy x y
    have nn : 0 ≤ dist (f x) (f y) := dist_nonneg
    have sm : 0 ≤ ∑ j, dist (u x j) (u y j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have S' : dist (π x) (π y) ≤ dist (f x) (f y) :=
      (hs x y).1.trans (unsquare nn (by linarith only
        [eng, sm, sq_nonneg (dist (g x) (g y)), sq_nonneg (h x-h y)]))
    have G : dist (g x) (g y) ≤ dist (f x) (f y) := unsquare nn (by linarith only
      [eng, sm, sq_nonneg (dist (s x) (s y)), sq_nonneg (h x-h y)])
    have H : h x-h y ≤ dist (f x) (f y) := unsquare nn (by linarith only
      [eng, sm, sq_nonneg (dist (s x) (s y)), sq_nonneg (dist (g x) (g y))])
    have big := mul_le_mul_of_nonneg_right hT8 nn
    by_cases he : i x = i y
    · have loc : dist x y ≤ dist (g x) (g y) + D*dist (π x) (π y) := same x y he
      nlinarith only [loc, G, mul_le_mul_of_nonneg_left S' hD,
        mul_le_mul_of_nonneg_right hTD nn]
    by_cases short : dist x y ≤ 2*dist (π x) (π y)
    · linarith only [short, S', big, nn]
    have path' : dist x y ≤ h x + dist (π x) (π y) + h y := path x y
    have hd : dist x y ≤ 4*h x := by linarith only [short, path', hxy]
    have hx : 0 < h x := by linarith only [hd, short, dist_nonneg (x := π x) (y := π y)]
    by_cases hc : h x ≤ 2*h y
    · have sep : h x ≤ C*dist x y := (le_max_left ..).trans (hsep x y he)
      have lo : 16*w*h x ≤ dist x y := calc
        _ ≤ 16*w*(C*dist x y) := mul_le_mul_of_nonneg_left sep (by positivity)
        _ = (w*(16*C))*dist x y := by ring
        _ = _ := by rw [wc, one_mul]
      obtain ⟨j, hj⟩ := detect x y hx hxy hc lo hd
      have term : dist (u x j) (u y j)^2 ≤ ∑ l, dist (u x l) (u y l)^2 :=
        Finset.single_le_sum (fun l _ => sq_nonneg (dist (u x l) (u y l))) (Finset.mem_univ j)
      have uj : dist (u x j) (u y j) ≤ dist (f x) (f y) := unsquare nn (by linarith only
        [eng, term, sq_nonneg (dist (s x) (s y)), sq_nonneg (dist (g x) (g y)),
         sq_nonneg (h x-h y)])
      calc
        dist x y = (w*(16*C))*dist x y := by rw [wc, one_mul]
        _ = (16*C)*(w*dist x y) := by ring
        _ ≤ (16*C)*(2*dist (u x j) (u y j)) := mul_le_mul_of_nonneg_left hj den.le
        _ = (32*C)*dist (u x j) (u y j) := by ring
        _ ≤ (32*C)*dist (f x) (f y) := mul_le_mul_of_nonneg_left uj (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hTC nn
    · linarith only [hd, hc, H, big]
  refine ⟨f, ?_⟩
  intro x y
  constructor
  · rcases le_total (h y) (h x) with H | H
    · exact ordered x y H
    · rw [dist_comm x y, dist_comm (f x) (f y)]
      exact ordered y x H
  · have rev : h y - h x ≤ 2*dist x y := by
      simpa only [dist_comm y x] using hmove y x
    have fw : h x - h y ≤ 2*dist x y := hmove x y
    have habs : |h x-h y| ≤ 2*dist x y := abs_le.mpr ⟨by linarith only [rev], fw⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at hsq
    have sg := pow_le_pow_left₀ dist_nonneg (hs x y).2 2
    have rg : dist (g x) (g y)^2 ≤ (2*D*C*dist x y)^2 :=
      pow_le_pow_left₀ dist_nonneg (gup x y) 2
    have sumcap : ∑ j, dist (u x j) (u y j)^2 ≤ (B:ℝ)*dist x y^2 := calc
      _ ≤ ∑ _j : Fin B, dist x y^2 := Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ dist_nonneg (hu x y j) 2
      _ = _ := by simp [nsmul_eq_mul]
    have rad : 0 ≤ K^2+(2*D*C)^2+4+(B:ℝ) := by positivity
    apply unsquare (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)
    rw [mul_pow, Real.sq_sqrt rad, energy]
    nlinarith only [hsq, sg, rg, sumcap]

end SpineAssembly
```
