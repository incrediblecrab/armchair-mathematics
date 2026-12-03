```lean
namespace NetGraphPaths

inductive Walk (G : Set RealL2) : RealL2 → RealL2 → ℝ → Prop where
  | segment (x y : RealL2) (inside : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • (y-x) ∈ G) :
      Walk G x y (dist x y)
  | join {x y z : RealL2} {a b : ℝ} :
      Walk G x y a → Walk G y z b → Walk G x z (a+b)
  | budget {x y : RealL2} {a b : ℝ} : Walk G x y a → a ≤ b → Walk G x y b

theorem Walk.refl {G : Set RealL2} {x : RealL2} (hx : x ∈ G) : Walk G x x 0 := by
  simpa only [dist_self] using Walk.segment x x (G := G) (by intro t ht; simpa using hx)

theorem Walk.reverse {G : Set RealL2} {x y : RealL2} {a : ℝ}
    (w : Walk G x y a) : Walk G y x a := by
  induction w with
  | segment x y inside =>
    rw [dist_comm]
    apply Walk.segment
    intro t ht
    have hu : 1-t ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have he : y + t • (x-y) = x + (1-t) • (y-x) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact inside _ hu
  | join _ _ ih₁ ih₂ => simpa only [add_comm] using ih₂.join ih₁
  | budget _ h ih => exact ih.budget h

noncomputable def bend (U V n : RealL2) (t : ℝ) : RealL2 :=
  U + t • (V-U) + ((dist V U / 2) * min t (1-t)) • n

theorem bend_zero (U V n : RealL2) : bend U V n 0 = U := by simp [bend]
theorem bend_one (U V n : RealL2) : bend U V n 1 = V := by simp [bend]

theorem bend_interpolate (U V n : RealL2) (a b t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (side : (a ≤ 1/2 ∧ b ≤ 1/2) ∨ (1/2 ≤ a ∧ 1/2 ≤ b)) :
    let s := a + t*(b-a)
    bend U V n a + t • (bend U V n b - bend U V n a) = bend U V n s := by
  dsimp only
  let s := a + t*(b-a)
  have interval (l : ℝ) (ha : l ≤ a) (hb : l ≤ b) : l ≤ s := by
    dsimp [s]
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]
  have interval' (l : ℝ) (ha : a ≤ l) (hb : b ≤ l) : s ≤ l := by
    dsimp [s]
    nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hb),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha)]
  have amp : min a (1-a) + t*(min b (1-b) - min a (1-a)) = min s (1-s) := by
    rcases side with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · have h := interval' _ ha hb
      rw [min_eq_left (show a ≤ 1-a by linarith), min_eq_left (show b ≤ 1-b by linarith),
        min_eq_left (show s ≤ 1-s by linarith)]
    · have h := interval _ ha hb
      rw [min_eq_right (show 1-a ≤ a by linarith), min_eq_right (show 1-b ≤ b by linarith),
        min_eq_right (show 1-s ≤ s by linarith)]
      dsimp [s]
      ring
  change _ = bend U V n s
  simp only [bend]
  rw [← amp]
  dsimp only [s]
  module

theorem bend_walk {G : Set RealL2} (U V n : RealL2)
    (mem : ∀ t ∈ Set.Icc (0:ℝ) 1, bend U V n t ∈ G)
    (upper : ∀ t s, dist (bend U V n t) (bend U V n s) ≤
      (3/2 : ℝ) * |t-s| * dist V U)
    (a b : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    Walk G (bend U V n a) (bend U V n b) ((3/2 : ℝ) * |a-b| * dist V U) := by
  let p := bend U V n
  let len (s t : ℝ) := (3/2 : ℝ) * |s-t| * dist V U
  have piece (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (side : (s ≤ 1/2 ∧ t ≤ 1/2) ∨ (1/2 ≤ s ∧ 1/2 ≤ t)) :
      Walk G (p s) (p t) (len s t) := by
    apply Walk.budget _ (upper s t)
    apply Walk.segment
    intro c hc
    change bend U V n s + c • (bend U V n t - bend U V n s) ∈ G
    rw [bend_interpolate U V n s t c hc side]
    apply mem
    constructor
    · nlinarith only [mul_nonneg hc.1 ht.1, mul_nonneg (sub_nonneg.mpr hc.2) hs.1]
    · nlinarith only [mul_nonneg hc.1 (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hs.2)]
  have cross (s t : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
      (sl : s ≤ 1/2) (tr : 1/2 ≤ t) : Walk G (p s) (p t) (len s t) := by
    have hm : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have w := (piece s _ hs hm (Or.inl ⟨sl,le_rfl⟩)).join
      (piece _ t hm ht (Or.inr ⟨le_rfl,tr⟩))
    apply w.budget
    dsimp [len]
    rw [abs_of_nonpos (sub_nonpos.mpr sl), abs_of_nonpos (sub_nonpos.mpr tr),
      abs_of_nonpos (sub_nonpos.mpr (sl.trans tr))]
    exact le_of_eq (by ring)
  by_cases al : a ≤ 1/2
  · by_cases bl : b ≤ 1/2
    · exact piece a b ha hb (Or.inl ⟨al,bl⟩)
    · exact cross a b ha hb al (le_of_not_ge bl)
  · by_cases bl : b ≤ 1/2
    · simpa only [len, abs_sub_comm b a] using (cross b a hb ha bl (le_of_not_ge al)).reverse
    · exact piece a b ha hb (Or.inr ⟨le_of_not_ge al,le_of_not_ge bl⟩)

theorem glue_routes {I : Type*} {G : Set RealL2} (p : I → ℝ → RealL2) (len : I → ℝ)
    (represent : ∀ x ∈ G, ∃ i t, t ∈ Set.Icc (0:ℝ) 1 ∧ x = p i t)
    (lower : ∀ i t s, |t-s| * len i ≤ dist (p i t) (p i s))
    (along : ∀ i t s, t ∈ Set.Icc (0:ℝ) 1 → s ∈ Set.Icc (0:ℝ) 1 →
      Walk G (p i t) (p i s) ((3/2 : ℝ) * |t-s| * len i))
    (vertices : ∀ i j e f, (e = 0 ∨ e = 1) → (f = 0 ∨ f = 1) →
      Walk G (p i e) (p j f) (48 * dist (p i e) (p j f)))
    (cross : ∀ i j, i ≠ j → ∀ t s, t ∈ Set.Icc (0:ℝ) 1 → s ∈ Set.Icc (0:ℝ) 1 →
      ∃ e f : ℝ, (e = 0 ∨ e = 1) ∧ (f = 0 ∨ f = 1) ∧
        (3/2 : ℝ) * |t-e| * len i + 48 * dist (p i e) (p j f) +
        (3/2 : ℝ) * |s-f| * len j ≤ 342 * dist (p i t) (p j s)) :
    ∀ x ∈ G, ∀ y ∈ G, Walk G x y (342 * dist x y) := by
  intro x hx y hy
  obtain ⟨i,t,ht,rfl⟩ := represent x hx
  obtain ⟨j,s,hs,rfl⟩ := represent y hy
  by_cases eq : i = j
  · subst j
    apply (along i t s ht hs).budget
    linarith only [lower i t s, dist_nonneg (x := p i t) (y := p i s)]
  · obtain ⟨e,f,he,hf,H⟩ := cross i j eq t s ht hs
    have endmem (z : ℝ) (hz : z = 0 ∨ z = 1) : z ∈ Set.Icc (0:ℝ) 1 := by
      rcases hz with rfl | rfl <;> constructor <;> norm_num
    exact (((along i t e ht (endmem e he)).join (vertices i j e f he hf)).join
      (along j s f hs (endmem f hf)).reverse).budget H

theorem tower_walk {G : Set RealL2} {X : Type*} [MetricSpace X]
    (N : ℕ → Set X) (v : ℕ → X → RealL2) (h : ℕ → ℝ) (L : ℕ)
    (hp : ∀ k, 0 < h k) (hd : ∀ k, h (k+1) = 2*h k)
    (mem : ∀ k ≤ L, ∀ x ∈ N k, v k x ∈ G)
    (parent : ∀ k < L, ∀ x ∈ N k, ∃ y ∈ N (k+1),
      dist x y ≤ 2*h k ∧ Walk G (v k x) (v (k+1) y) (6*h k))
    (lateral : ∀ k ≤ L, ∀ x ∈ N k, ∀ y ∈ N k, dist x y ≤ 8*h k →
      Walk G (v k x) (v k y) (12*h k))
    (m n : ℕ) (x y : X) (hm : m ≤ L) (hn : n ≤ L) (hx : x ∈ N m) (hy : y ∈ N n)
    (hsmall : v m x ≠ v n y → h (max m n) ≤ 2 * dist (v m x) (v n y))
    (hbase : dist x y ≤ dist (v m x) (v n y)) (htop : dist x y ≤ 4*h L) :
    Walk G (v m x) (v n y) (48 * dist (v m x) (v n y)) := by
  classical
  by_cases he : v m x = v n y
  · rw [← he, dist_self, mul_zero]
    exact Walk.refl (mem m hm x hx)
  let δ := dist (v m x) (v n y)
  have H : ∃ j, max m n ≤ j ∧ dist x y ≤ 4*h j := ⟨L, max_le hm hn, htop⟩
  let j := Nat.find H
  have spec : max m n ≤ j ∧ dist x y ≤ 4*h j := Nat.find_spec H
  have hjL : j ≤ L := Nat.find_min' H ⟨max_le hm hn, htop⟩
  have hj : h j ≤ 2*δ := by
    by_cases hj0 : j = max m n
    · rw [hj0]
      exact hsmall he
    have hprev : ¬ (max m n ≤ j-1 ∧ dist x y ≤ 4*h (j-1)) :=
      Nat.find_min H (show j-1 < j by omega)
    have hlt : 4*h (j-1) < dist x y := lt_of_not_ge (fun hu => hprev ⟨by omega,hu⟩)
    have d := hd (j-1)
    rw [show j-1+1 = j by omega] at d
    change dist x y ≤ δ at hbase
    linarith only [d,hlt,hbase,hp (j-1)]
  have ancestor (i : ℕ) (o : X) (ho : o ∈ N i) (k : ℕ) (hik : i ≤ k) (hk : k ≤ L) :
      ∃ w ∈ N k, dist o w ≤ 2*(h k-h i) ∧
        Walk G (v i o) (v k w) (6*(h k-h i)) := by
    induction k with
    | zero =>
      have ei : i = 0 := by omega
      subst i
      exact ⟨o, ho, by simp, by simpa using Walk.refl (mem 0 hk o ho)⟩
    | succ k ih =>
      by_cases ei : i = k+1
      · subst i
        exact ⟨o,ho,by simp,by simpa using Walk.refl (mem _ hk o ho)⟩
      obtain ⟨w, hw, hwD, hwP⟩ := ih (by omega) (by omega)
      obtain ⟨z, hz, hzD, hzP⟩ := parent k (by omega) w hw
      refine ⟨z,hz,?_,(hwP.join hzP).budget ?_⟩
      · linarith only [dist_triangle o w z, hwD, hzD, hd k]
      · linarith only [hd k]
  obtain ⟨w,hw,hwD,hwP⟩ := ancestor m x hx j ((le_max_left m n).trans spec.1) hjL
  obtain ⟨z,hz,hzD,hzP⟩ := ancestor n y hy j ((le_max_right m n).trans spec.1) hjL
  have hwz : dist w z ≤ 8*h j := by
    rw [dist_comm x w] at hwD
    linarith only [dist_triangle w x z, dist_triangle x y z, hwD,hzD,spec.2,hp m,hp n]
  apply ((hwP.join (lateral j hjL w hw z hz hwz)).join hzP.reverse).budget
  change _ ≤ 48*δ
  linarith only [hj,hp m,hp n]

end NetGraphPaths
```
