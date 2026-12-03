```lean
namespace SparseTests

private theorem thin {X : Type*} [MetricSpace X] (A : Finset X) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ B : Finset X, B ⊆ A ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → δ ≤ dist x y) ∧
      ∀ x ∈ A, ∃ z ∈ B, dist x z ≤ δ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x A hx ih =>
    obtain ⟨B, hBA, hsep, hcov⟩ := ih
    by_cases hn : ∃ z ∈ B, dist x z ≤ δ
    · refine ⟨B, fun z hz => Finset.mem_insert_of_mem (hBA hz), hsep, ?_⟩
      intro y hy
      rcases Finset.mem_insert.mp hy with he | hy
      · simpa only [he] using hn
      · exact hcov y hy
    · have far (z : X) (hz : z ∈ B) : δ ≤ dist x z :=
        (lt_of_not_ge (fun h => hn ⟨z, hz, h⟩)).le
      refine ⟨insert x B, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with he | hz
        · exact Finset.mem_insert.mpr (Or.inl he)
        · exact Finset.mem_insert_of_mem (hBA hz)
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with he | hu
        · subst u
          rcases Finset.mem_insert.mp hv with he | hv
          · exact (huv he.symm).elim
          · exact far v hv
        · rcases Finset.mem_insert.mp hv with he | hv
          · subst v
            rw [dist_comm]
            exact far u hu
          · exact hsep u hu v hv huv
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · exact ⟨x, Finset.mem_insert_self .., by simpa only [he, dist_self] using hδ⟩
        · obtain ⟨z, hz, hd⟩ := hcov y hy
          exact ⟨z, Finset.mem_insert_of_mem hz, hd⟩

private theorem nets (X : Type*) [MetricSpace X] [Fintype X]
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hbase : ∀ x y : X, x ≠ y → r 0 ≤ dist x y) :
    ∃ net : ℕ → Finset X, (∀ x, x ∈ net 0) ∧ Antitone net ∧
      (∀ i, ∀ x ∈ net i, ∀ y ∈ net i, x ≠ y → r i ≤ dist x y) ∧
      ∀ i, ∀ x ∈ net i, ∃ z ∈ net (i+1), dist x z ≤ r (i+1) := by
  classical
  let next (i : ℕ) (A : Finset X) := Classical.choose (thin A (r (i+1)) (hr _))
  let net : ℕ → Finset X := Nat.rec Finset.univ (fun i A => next i A)
  have spec (i : ℕ) : net (i+1) ⊆ net i ∧
      (∀ x ∈ net (i+1), ∀ y ∈ net (i+1), x ≠ y → r (i+1) ≤ dist x y) ∧
      ∀ x ∈ net i, ∃ z ∈ net (i+1), dist x z ≤ r (i+1) :=
    Classical.choose_spec (thin (net i) (r (i+1)) (hr _))
  refine ⟨net, fun x => Finset.mem_univ x,
    antitone_nat_of_succ_le (fun i => (spec i).1), ?_, fun i => (spec i).2.2⟩
  intro i
  cases i with
  | zero => exact fun x _ y _ h => hbase x y h
  | succ i => exact (spec i).2.1

private theorem bracket (r : ℕ → ℝ) (dbl : ∀ i, r (i+1) = 2*r i) (L d : ℝ)
    (h0 : L*r 0 ≤ d) (m : ℕ) (htop : d < 2*L*r m) :
    ∃ i ≤ m, L*r i ≤ d ∧ d < 2*L*r i := by
  induction m with
  | zero => exact ⟨0, le_rfl, h0, htop⟩
  | succ m ih =>
    by_cases hd : d < 2*L*r m
    · obtain ⟨i, hi, hl, hu⟩ := ih hd
      exact ⟨i, hi.trans (Nat.le_succ m), hl, hu⟩
    · refine ⟨m+1, le_rfl, ?_, htop⟩
      rw [dbl m]
      linarith only [le_of_not_gt hd]

private theorem scales (X : Type*) [MetricSpace X] [Fintype X] (L : ℝ) (hL : 1 ≤ L) :
    ∃ (r : ℕ → ℝ) (m : ℕ), (∀ i, 0 < r i) ∧ (∀ i, r (i+1) = 2*r i) ∧
      (∀ x y : X, x ≠ y → r 0 ≤ dist x y) ∧
      ∀ x y : X, x ≠ y → ∃ i ≤ m, L*r i ≤ dist x y ∧ dist x y < 2*L*r i := by
  classical
  let A : Finset ℝ := insert 1 (Finset.univ.image (fun p : X × X => dist p.1 p.2))
  let B := A.filter (fun t => 0 < t)
  have hone : (1 : ℝ) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_insert_self .., by norm_num⟩
  have hB : B.Nonempty := ⟨1, hone⟩
  let lo := B.min' hB
  let hi := B.max' hB
  have hlo : 0 < lo := (Finset.mem_filter.mp (B.min'_mem hB)).2
  have hit {x y : X} (h : x ≠ y) : dist x y ∈ B := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩), dist_pos.mpr h⟩
  have hL0 : 0 < L := by linarith only [hL]
  let r (i : ℕ) := (2 : ℝ)^i * (lo/L)
  have pos (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have dbl (i : ℕ) : r (i+1) = 2*r i := by dsimp only [r]; rw [pow_succ]; ring
  have val (i : ℕ) : L*r i = (2 : ℝ)^i * lo := by dsimp only [r]; field_simp [ne_of_gt hL0]
  have rz : L*r 0 = lo := by simpa only [pow_zero, one_mul] using val 0
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (hi/lo) (by norm_num : (1:ℝ) < 2)
  have ht : hi < L*r m := by rw [val]; exact (div_lt_iff₀ hlo).mp hm
  refine ⟨r, m, pos, dbl, ?_, ?_⟩
  · intro x y h
    have hv := mul_le_mul_of_nonneg_right hL (pos 0).le
    have hd : lo ≤ dist x y := B.min'_le _ (hit h)
    linarith only [hv, rz, hd]
  · intro x y h
    refine bracket r dbl L (dist x y) ?_ m ?_
    · rw [rz]
      exact B.min'_le _ (hit h)
    · have hd : dist x y ≤ hi := B.le_max' _ (hit h)
      linarith only [hd, ht, mul_pos hL0 (pos m)]

private theorem charge {S : Set RealL2} {b : ℕ} (hb : DoublingAtMost S b)
    (net : ℕ → Finset S) (start : ∀ x, x ∈ net 0) (down : Antitone net)
    (r : ℕ → ℝ) (mono : Monotone r) (pos : ∀ i, 0 < r i)
    (sep : ∀ i, ∀ x ∈ net i, ∀ y ∈ net i, x ≠ y → r i ≤ dist x y)
    (m n : ℕ) (R : ℝ) (hR : 0 ≤ R) (hn : 2*R < (2 : ℝ)^n) :
    ∃ test : S → Finset S, (∀ x, (test x).card ≤ b^n) ∧
      ∀ i ≤ m, ∀ x ∈ net i, ∀ y ∈ net i, dist x y ≤ R*r i →
        y ∈ test x ∨ x ∈ test y := by
  classical
  let I (x : S) := (Finset.range (m+1)).filter (fun i => x ∈ net i)
  have nz (x : S) : (I x).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), start x⟩⟩
  let h (x : S) := (I x).max' (nz x)
  have last (x : S) : x ∈ net (h x) ∧ ∀ i ≤ m, x ∈ net i → i ≤ h x := by
    refine ⟨(Finset.mem_filter.mp ((I x).max'_mem (nz x))).2, ?_⟩
    intro i hi hx
    exact (I x).le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx⟩)
  let test (x : S) := (net (h x)).filter (fun y => dist y x ≤ R*r (h x))
  refine ⟨test, ?_, ?_⟩
  · intro x
    have hr := pos (h x)
    apply prism_pack_labels hb (fun y : S => y) (r (h x)/2) (by positivity) n x (test x)
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      have strict := mul_lt_mul_of_pos_right hn hr
      change dist y x < (2 : ℝ)^n * (r (h x)/2)
      linarith only [hy', strict]
    · intro y hy z hz hyz
      have hs := sep (h x) y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hyz
      change 2*(r (h x)/2) ≤ dist y z
      linarith only [hs]
  · have includeAt (x y : S) (i : ℕ) (hi : i ≤ m) (hx : x ∈ net i)
        (hxy : h x ≤ h y) (hd : dist y x ≤ R*r i) : y ∈ test x := by
      apply Finset.mem_filter.mpr
      refine ⟨down hxy (last y).1, hd.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (mono ((last x).2 i hi hx)) hR
    intro i hi x hx y hy hd
    rcases le_total (h x) (h y) with hxy | hyx
    · exact Or.inl (includeAt x y i hi hx hxy (by simpa only [dist_comm y x] using hd))
    · exact Or.inr (includeAt y x i hi hy hyx hd)

private theorem via {Z : Type*} [PseudoMetricSpace Z] (x y p q : Z) :
    dist x y ≤ dist x p + dist p q + dist y q := by
  have h := dist_triangle p q y
  rw [dist_comm q y] at h
  linarith only [h, dist_triangle x p y]

universe u

theorem finite_sparse_tests {S : Set RealL2} [Fintype S] {b : ℕ} (hb : DoublingAtMost S b)
    (T : ℝ) (hT : 1 ≤ T) (n : ℕ) (hn : 64*(T+1)+8 < (2:ℝ)^n) :
    ∃ test : S → Finset S, (∀ x, (test x).card ≤ b^n) ∧
      ∀ (Y : Type u) [PseudoMetricSpace Y] (f : S → Y),
        (∀ x, ∀ y ∈ test x, dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ T * dist x y) →
        ∀ x y, (3/4:ℝ)*dist x y ≤ dist (f x) (f y) ∧
          dist (f x) (f y) ≤ (5/4:ℝ)*T*dist x y := by
  classical
  let L : ℝ := 16*(T+1)
  let R : ℝ := 2*L+4
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hR : 2 ≤ R := by dsimp only [R]; linarith
  have hn' : 2*R < (2:ℝ)^n := by dsimp only [R,L]; linarith only [hn]
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨r,m,pos,dbl,base,levels⟩ := scales S L hL
  obtain ⟨net,start,down,sep,cover⟩ := nets S r (fun i => (pos i).le) base
  have mono : Monotone r := monotone_nat_of_le_succ (fun i => by rw [dbl i]; linarith [pos i])
  obtain ⟨test,count,covers⟩ := charge hb net start down r mono pos sep m n R (by linarith) hn'
  refine ⟨test,count,?_⟩
  intro Y inst f hf
  have edge (i : ℕ) (hi : i ≤ m) (p q : S) (hp : p ∈ net i) (hq : q ∈ net i)
      (hd : dist p q ≤ R*r i) :
      dist p q ≤ dist (f p) (f q) ∧ dist (f p) (f q) ≤ T*dist p q := by
    rcases covers i hi p hp q hq hd with h | h
    · exact hf p q h
    · simpa only [dist_comm q p, dist_comm (f q) (f p)] using hf q p h
  have route (x : S) (i : ℕ) (hi : i ≤ m) : ∃ p ∈ net i,
      dist x p ≤ 2*r i ∧ dist (f x) (f p) ≤ 2*T*r i := by
    induction i with
    | zero =>
      have hr := pos 0
      exact ⟨x,start x, by rw [dist_self]; positivity, by rw [dist_self]; positivity⟩
    | succ i ih =>
      have him : i ≤ m := by omega
      obtain ⟨p,hp,hxp,hfxp⟩ := ih him
      obtain ⟨q,hq,hpq⟩ := cover i p hp
      have short : dist p q ≤ R*r i := calc
        dist p q ≤ r (i+1) := hpq
        _ = 2*r i := dbl i
        _ ≤ R*r i := mul_le_mul_of_nonneg_right hR (pos i).le
      have ht := (edge i him p q hp (down (Nat.le_succ i) hq) short).2.trans
        (mul_le_mul_of_nonneg_left hpq hT0)
      rw [dbl i] at hpq ht
      refine ⟨q,hq,?_,?_⟩ <;> rw [dbl i]
      · linarith only [dist_triangle x p q,hxp,hpq]
      · linarith only [dist_triangle (f x) (f p) (f q),hfxp,ht]
  intro x y
  by_cases he : x = y
  · subst y
    simp
  obtain ⟨i,hi,hl,hu⟩ := levels x y he
  obtain ⟨p,hp,hx,hfx⟩ := route x i hi
  obtain ⟨q,hq,hy,hfy⟩ := route y i hi
  have back := via p q x y
  rw [dist_comm p x, dist_comm q y] at back
  have short : dist p q ≤ R*r i := by dsimp only [R]; linarith only [back,hx,hy,hu]
  obtain ⟨slo,shi⟩ := edge i hi p q hp hq short
  have fback := via (f p) (f q) (f x) (f y)
  rw [dist_comm (f p) (f x), dist_comm (f q) (f y)] at fback
  have tu := mul_le_mul_of_nonneg_left
    (show dist p q ≤ dist x y + 4*r i by linarith only [back,hx,hy]) hT0
  dsimp only [L] at hl
  have h32 : 32*r i ≤ dist x y := by
    nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hT) (pos i).le]
  have budget := mul_le_mul_of_nonneg_left h32 hT0
  constructor
  · linarith only [via x y p q,hx,hy,slo,fback,hfx,hfy,hl]
  · linarith only [via (f x) (f y) (f p) (f q),hfx,hfy,shi,tu,budget]

end SparseTests
```
