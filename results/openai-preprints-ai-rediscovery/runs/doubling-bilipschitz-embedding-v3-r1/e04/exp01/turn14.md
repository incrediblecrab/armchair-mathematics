```lean
namespace NetGraphPacking

structure Certificate (S G : Set RealL2) where
  scale : ℕ → ℝ
  positive : ∀ k, 0 < scale k
  growth : ∀ i j, i + 9 ≤ j → 512 * scale i ≤ scale j
  net : ℕ → Set S
  separated : ∀ k, ∀ a ∈ net k, ∀ c ∈ net k, a ≠ c → scale k ≤ dist a c
  layer : G → ℕ
  left : G → S
  right : G → S
  tag : G → Fin 3
  sites : ∀ p, left p ∈ net (layer p) ∧ right p ∈ net (layer p)
  closeLeft : ∀ p : G, dist (p : RealL2) (left p : RealL2) ≤ 14 * scale (layer p)
  closeRight : ∀ p : G, dist (p : RealL2) (right p : RealL2) ≤ 14 * scale (layer p)
  height : G → ℝ
  heightLip : ∀ p q, |height p - height q| ≤ dist p q
  heightLo : ∀ p, layer p ≠ 0 → scale (layer p) ≤ height p
  heightHi : ∀ p, height p ≤ 2 * scale (layer p)
  param : G → ℝ
  chord : ∀ p q, layer p = layer q →
    ((left p, right p), tag p) = ((left q, right q), tag q) →
    |param p - param q| ≤ dist p q ∧ dist p q ≤ (3/2 : ℝ) * |param p - param q|

private theorem fiberCap {I K : Type*} (A : Finset I) (keys : Finset K)
    (key : I → K) (N : ℕ) (hkey : ∀ i ∈ A, key i ∈ keys)
    (hf : ∀ k ∈ keys, ∀ B : Finset I, B ⊆ A →
      (∀ i ∈ B, key i = k) → B.card ≤ N) :
    A.card ≤ keys.card * N := by
  classical
  let F (k : K) := A.filter (fun i => key i = k)
  have hc : A ⊆ keys.biUnion F := by
    intro i hi
    exact Finset.mem_biUnion.mpr
      ⟨key i, hkey i hi, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  calc
    A.card ≤ (keys.biUnion F).card := Finset.card_le_card hc
    _ ≤ ∑ k ∈ keys, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ keys, N := by
      apply Finset.sum_le_sum
      intro k hk
      apply hf k hk
      · exact Finset.filter_subset _ _
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
    _ = _ := by simp

private theorem intervalCap {I : Type*} (A : Finset I) (p : I → ℝ)
    (a step : ℝ) (m : ℕ)
    (hwin : ∀ i ∈ A, a ≤ p i ∧ p i < a + (m : ℝ)*step)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → step ≤ |p i - p j|) :
    A.card ≤ m := by
  classical
  induction m generalizing A with
  | zero =>
    have h : A = ∅ := by
      by_contra hn
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      obtain ⟨l,u⟩ := hwin i hi
      simp only [Nat.cast_zero, zero_mul, add_zero] at u
      exact (not_lt_of_ge l) u
    simp [h]
  | succ m ih =>
    let L := A.filter (fun i => p i < a + (m : ℝ)*step)
    let R := A.filter (fun i => a + (m : ℝ)*step ≤ p i)
    have hL : L.card ≤ m := by
      apply ih
      · intro i hi
        obtain ⟨hi',hlt⟩ := Finset.mem_filter.mp hi
        exact ⟨(hwin i hi').1, hlt⟩
      · intro i hi j hj
        exact hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    have hR : R.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      by_contra hij
      obtain ⟨hi', hil⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj', hjl⟩ := Finset.mem_filter.mp hj
      have tiu := (hwin i hi').2
      have tju := (hwin j hj').2
      rw [Nat.cast_succ, add_mul, one_mul] at tiu tju
      exact (not_lt_of_ge (hsep i hi' j hj' hij))
        (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hc : A ⊆ L ∪ R := by
      intro i hi
      by_cases h : p i < a + (m : ℝ)*step
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,h⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,le_of_not_gt h⟩))
    exact (Finset.card_le_card hc).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add hL hR))

private theorem arcCap {X : Type*} [PseudoMetricSpace X]
    (A : Finset X) (τ : X → ℝ) (x : X) (r : ℝ)
    (hball : ∀ i ∈ A, dist i x < r)
    (hsep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r/2 ≤ dist i j)
    (hedge : ∀ i ∈ A, ∀ j ∈ A, |τ i - τ j| ≤ dist i j ∧
      dist i j ≤ (3/2 : ℝ)*|τ i - τ j|) :
    A.card ≤ 12 := by
  classical
  by_cases hA : A = ∅
  · simp [hA]
  obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hA
  apply intervalCap A τ (τ o - 2*r) (r/3) 12
  · intro i hi
    have T := dist_triangle i x o
    rw [dist_comm x o] at T
    have H : |τ i - τ o| < 2*r := by
      linarith only [(hedge i hi o ho).1, T, hball i hi, hball o ho]
    obtain ⟨l,u⟩ := abs_lt.mp H
    constructor <;> norm_num <;> linarith
  · intro i hi j hj hij
    linarith only [hsep i hi j hj hij, (hedge i hi j hj).2]

private theorem doublingOfCap {G : Set RealL2} (N : ℕ)
    (cap : ∀ x : G, ∀ r : ℝ, 0 < r → ∀ A : Finset G,
      (∀ y ∈ A, dist y x < r) →
      (∀ y ∈ A, ∀ z ∈ A, y ≠ z → r/2 ≤ dist y z) → A.card ≤ N) :
    DoublingAtMost G N := by
  classical
  intro x r hr
  by_contra hno
  have grow (n : ℕ) (hn : n ≤ N+1) : ∃ A : Finset G, A.card = n ∧
      (∀ y ∈ A, dist y x < r) ∧
      (∀ y ∈ A, ∀ z ∈ A, y ≠ z → r/2 ≤ dist y z) := by
    induction n with
    | zero => exact ⟨∅, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨A, hcard, hball, hsep⟩ := ih (by omega)
      have hbad : ∃ y : G, dist y x < r ∧ ∀ z ∈ A, r/2 ≤ dist y z := by
        by_contra! h
        exact hno ⟨A, by omega, h⟩
      obtain ⟨y, hy, hfar⟩ := hbad
      have hyA : y ∉ A := by
        intro h
        have H := hfar y h
        rw [dist_self] at H
        linarith
      refine ⟨insert y A, by rw [Finset.card_insert_of_notMem hyA, hcard], ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | ha
        · simpa only [he] using (show dist z x < r from he ▸ hy)
        · exact hball z ha
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with eu | ua
        · rcases Finset.mem_insert.mp hv with ev | va
          · exact (huv (eu.trans ev.symm)).elim
          · simpa only [eu] using hfar v va
        · rcases Finset.mem_insert.mp hv with ev | va
          · rw [ev, dist_comm]
            exact hfar u ua
          · exact hsep u ua v va huv
  obtain ⟨A, hc, hb, hs⟩ := grow (N+1) le_rfl
  have := cap x r hr A hb hs
  omega

theorem Certificate.doubling {S G : Set RealL2} {b : ℕ}
    (d : Certificate S G) (hb : DoublingAtMost S b) :
    DoublingAtMost G (b^5 + 9*(b^10*b^10*3*12)) := by
  classical
  apply doublingOfCap
  intro x r hr A hball hsep
  let F := A.filter (fun p => 128*d.scale (d.layer p) ≤ r)
  let C := A.filter (fun p => r < 128*d.scale (d.layer p))
  have hFA : F ⊆ A := Finset.filter_subset _ _
  have hCA : C ⊆ A := Finset.filter_subset _ _
  have hfine : F.card ≤ b^5 := by
    by_cases hem : F = ∅
    · simp [hem]
    obtain ⟨o, ho⟩ := Finset.nonempty_iff_ne_empty.mpr hem
    have near (p : G) (hp : p ∈ F) : dist (p : RealL2) (d.left p : RealL2) ≤ r/8 := by
      have H : 128*d.scale (d.layer p) ≤ r := (Finset.mem_filter.mp hp).2
      linarith only [H, d.closeLeft p, d.positive (d.layer p)]
    have ball (p : G) (hp : p ∈ F) : dist (d.left p : RealL2) (x : RealL2) < 9*r/8 := by
      have T := dist_triangle (d.left p : RealL2) (p : RealL2) (x : RealL2)
      rw [dist_comm (d.left p : RealL2) (p : RealL2)] at T
      have H : dist (p : RealL2) (x : RealL2) < r := hball p (hFA hp)
      linarith only [T, H, near p hp]
    apply prism_pack_labels hb d.left (r/8) (by positivity) 5 (d.left o) F
    · intro p hp
      change dist (d.left p : RealL2) (d.left o : RealL2) < _
      have T := dist_triangle (d.left p : RealL2) (x : RealL2) (d.left o : RealL2)
      rw [dist_comm (x : RealL2) (d.left o : RealL2)] at T
      linarith only [T, ball p hp, ball o ho, hr]
    · intro i hi j hj hij
      change 2*(r/8) ≤ dist (d.left i : RealL2) (d.left j : RealL2)
      have T := dist_triangle (d.left i : RealL2) (d.left j : RealL2) (j : RealL2)
      rw [dist_comm (d.left j : RealL2) (j : RealL2)] at T
      have H : r/2 ≤ dist (i : RealL2) (j : RealL2) := hsep i (hFA hi) j (hFA hj) hij
      linarith only [H, T, dist_triangle (i : RealL2) (d.left i : RealL2) (j : RealL2),
        near i hi, near j hj]
  let J := C.image d.layer
  have levelBounds (k : ℕ) (hk : k ∈ J) :
      r < 128*d.scale k ∧ d.height x-r < 2*d.scale k ∧
      (k ≠ 0 → d.scale k < d.height x+r) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨lo,hi⟩ := abs_lt.mp ((d.heightLip p x).trans_lt (hball p (hCA hp)))
    refine ⟨(Finset.mem_filter.mp hp).2, ?_, ?_⟩
    · linarith only [lo, d.heightHi p]
    · intro h
      linarith only [hi, d.heightLo p h]
  have hJ : J.card ≤ 9 := by
    by_cases he : J = ∅
    · simp [he]
    let i := J.min' (Finset.nonempty_iff_ne_empty.mpr he)
    have hi : i ∈ J := Finset.min'_mem _ _
    have sub : J ⊆ Finset.Ico i (i+9) := by
      intro j hj
      apply Finset.mem_Ico.mpr
      refine ⟨Finset.min'_le _ _ hj, ?_⟩
      by_contra! h
      have hu := (levelBounds j hj).2.2 (by omega)
      linarith only [hu, (levelBounds i hi).1, (levelBounds i hi).2.1,
        d.growth i j h, d.positive i]
    simpa using Finset.card_le_card sub
  have layerCap (k : ℕ) (B : Finset G) (hB : B ⊆ C)
      (hk : ∀ p ∈ B, d.layer p = k) : B.card ≤ b^10*b^10*3*12 := by
    have siteCap (w : G → S)
        (close : ∀ p : G, dist (p : RealL2) (w p : RealL2) ≤ 14*d.scale (d.layer p))
        (mem : ∀ p, w p ∈ d.net (d.layer p)) : (B.image w).card ≤ b^10 := by
      by_cases hem : B = ∅
      · simp [hem]
      obtain ⟨o,ho⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have ball (p : G) (hp : p ∈ B) : dist (w p : RealL2) (x : RealL2) < 256*d.scale k := by
        have large : r < 128*d.scale (d.layer p) := (Finset.mem_filter.mp (hB hp)).2
        have near := close p
        rw [hk p hp] at large near
        have T := dist_triangle (w p : RealL2) (p : RealL2) (x : RealL2)
        rw [dist_comm (w p : RealL2) (p : RealL2)] at T
        have H : dist (p : RealL2) (x : RealL2) < r := hball p (hCA (hB hp))
        linarith only [T, H, near, large, d.positive k]
      apply prism_pack_labels hb id (d.scale k/2) (half_pos (d.positive k)) 10 (w o) (B.image w)
      · intro a ha
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
        change dist (w p : RealL2) (w o : RealL2) < _
        have T := dist_triangle (w p : RealL2) (x : RealL2) (w o : RealL2)
        rw [dist_comm (x : RealL2) (w o : RealL2)] at T
        linarith only [T, ball p hp, ball o ho]
      · intro a ha c hc hac
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
        have mp : w p ∈ d.net k := by simpa only [hk p hp] using mem p
        have mq : w q ∈ d.net k := by simpa only [hk q hq] using mem q
        change 2*(d.scale k/2) ≤ dist (w p) (w q)
        linarith only [d.separated k _ mp _ mq hac]
    let keys := (B.image d.left ×ˢ B.image d.right) ×ˢ (Finset.univ : Finset (Fin 3))
    let key (p : G) := ((d.left p, d.right p), d.tag p)
    have count : B.card ≤ keys.card * 12 := by
      apply fiberCap B keys key 12
      · intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩, Finset.mem_univ _⟩
      · intro e _ T hT he
        apply arcCap T d.param x r
        · intro p hp
          exact hball p (hCA (hB (hT hp)))
        · intro p hp q hq
          exact hsep p (hCA (hB (hT hp))) q (hCA (hB (hT hq)))
        · intro p hp q hq
          exact d.chord p q ((hk p (hT hp)).trans (hk q (hT hq)).symm)
            ((he p hp).trans (he q hq).symm)
    apply count.trans
    have hl := siteCap d.left d.closeLeft (fun p => (d.sites p).1)
    have hv := siteCap d.right d.closeRight (fun p => (d.sites p).2)
    simpa [keys] using Nat.mul_le_mul_right 12
      (Nat.mul_le_mul_right 3 (Nat.mul_le_mul hl hv))
  have hcoarse : C.card ≤ 9*(b^10*b^10*3*12) := by
    have bound := fiberCap C J d.layer (b^10*b^10*3*12)
      (fun p hp => Finset.mem_image_of_mem _ hp) (fun k _ B hB hk => layerCap k B hB hk)
    exact bound.trans (Nat.mul_le_mul_right _ hJ)
  have sub : A ⊆ F ∪ C := by
    intro p hp
    by_cases h : 128*d.scale (d.layer p) ≤ r
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,lt_of_not_ge h⟩)
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hfine hcoarse))

def arcSet {I : Type*} (point : I → ℝ → RealL2) : Set RealL2 :=
  {x | ∃ i t, t ∈ Set.Icc (0 : ℝ) 1 ∧ x = point i t}

theorem arcSet_doubling {I : Type*} {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (h : ℕ → ℝ) (hp : ∀ k, 0 < h k)
    (grow : ∀ i j, i+9 ≤ j → 512*h i ≤ h j)
    (N : ℕ → Set S)
    (sep : ∀ k, ∀ a ∈ N k, ∀ c ∈ N k, a ≠ c → h k ≤ dist a c)
    (k : I → ℕ) (u v : I → S) (tag : I → Fin 3)
    (uniqueKey : ∀ i j, k i = k j →
      ((u i,v i),tag i) = ((u j,v j),tag j) → i = j)
    (sites : ∀ i, u i ∈ N (k i) ∧ v i ∈ N (k i))
    (point : I → ℝ → RealL2) (len : I → ℝ) (H : RealL2) (hH : ‖H‖ = 1)
    (close : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      dist (point i t) (u i : RealL2) ≤ 14*h (k i) ∧
      dist (point i t) (v i : RealL2) ≤ 14*h (k i))
    (height : ∀ i t, t ∈ Set.Icc (0 : ℝ) 1 →
      (k i ≠ 0 → h (k i) ≤ inner ℝ (point i t) H) ∧
      inner ℝ (point i t) H ≤ 2*h (k i))
    (chord : ∀ i t s, t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (0 : ℝ) 1 →
      |t * len i - s * len i| ≤ dist (point i t) (point i s) ∧
      dist (point i t) (point i s) ≤ (3/2 : ℝ)*|t * len i - s * len i|) :
    DoublingAtMost (arcSet point) (b^5 + 9*(b^10*b^10*3*12)) := by
  classical
  let G := arcSet point
  have represent (p : G) : ∃ i t, t ∈ Set.Icc (0:ℝ) 1 ∧ (p : RealL2) = point i t :=
    p.property
  choose e τ hτ he using represent
  apply Certificate.doubling (S := S) (G := G) _ hb
  refine {
    scale := h, positive := hp, growth := grow, net := N, separated := sep
    layer := fun p => k (e p), left := fun p => u (e p), right := fun p => v (e p)
    tag := fun p => tag (e p), sites := fun p => sites (e p)
    closeLeft := ?_, closeRight := ?_, height := fun p => inner ℝ (p : RealL2) H
    heightLip := ?_, heightLo := ?_, heightHi := ?_
    param := fun p => τ p * len (e p), chord := ?_ }
  · intro p
    rw [he p]
    exact (close _ _ (hτ p)).1
  · intro p
    rw [he p]
    exact (close _ _ (hτ p)).2
  · intro p q
    change |inner ℝ (p : RealL2) H - inner ℝ (q : RealL2) H| ≤
      dist (p : RealL2) (q : RealL2)
    rw [← inner_sub_left, dist_eq_norm]
    simpa only [hH, mul_one] using abs_real_inner_le_norm ((p : RealL2) - q) H
  · intro p hk
    rw [he p]
    exact (height _ _ (hτ p)).1 hk
  · intro p
    rw [he p]
    exact (height _ _ (hτ p)).2
  · intro p q hk hkey
    have eq := uniqueKey _ _ hk hkey
    change |τ p * len (e p) - τ q * len (e q)| ≤ dist (p : RealL2) (q : RealL2) ∧
      dist (p : RealL2) (q : RealL2) ≤ (3/2 : ℝ)*|τ p * len (e p) - τ q * len (e q)|
    rw [he p, he q, ← eq]
    exact chord _ _ _ (hτ p) (hτ q)

end NetGraphPacking
```
