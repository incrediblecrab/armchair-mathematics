```lean
namespace FiveCone

private theorem floorSum {V : Type} (s : Finset V) (f : V → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, k ≤ f i) : s.card * k ≤ ∑ i ∈ s, f i := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum (f := fun _ => k) (g := f) h)

private theorem strictFloorSum {V : Type} (s : Finset V) (f : V → ℕ) (k : ℕ)
    (h : ∀ i ∈ s, k ≤ f i) (i : V) (hi : i ∈ s) (hlt : k < f i) :
    s.card * k < ∑ j ∈ s, f j := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_lt_sum (f := fun _ => k) (g := f) h ⟨i, hi, hlt⟩)

private theorem capacity {V : Type} [DecidableEq V] (f : V → Finset V)
    (anti : ∀ i j, j ∈ f i → i ∉ f j) (s : Finset V) :
    2 * (∑ i ∈ s, (f i ∩ s).card) + s.card ≤ s.card * s.card := by
  classical
  let g (i j : V) : ℕ := if j ∈ f i then 1 else 0
  have row (i : V) : (f i ∩ s).card = ∑ j ∈ s, g i j := by
    have he : s.filter (fun j => j ∈ f i) = f i ∩ s := by
      ext j
      simp [and_comm]
    simp only [g, ← Finset.sum_filter, he, Finset.sum_const, nsmul_eq_mul, mul_one]
  have pair (i j : V) : g i j + g j i + (if i = j then 1 else 0) ≤ 1 := by
    by_cases h : i = j
    · subst j
      have hn : i ∉ f i := fun hi => anti i i hi hi
      simp [g, hn]
    · by_cases he : j ∈ f i
      · simp [g, h, he, anti i j he]
      · by_cases hb : i ∈ f j <;> simp [g, h, he, hb]
  have diag : (∑ i ∈ s, ∑ j ∈ s, if i = j then (1 : ℕ) else 0) = s.card := by
    calc
      _ = ∑ _i ∈ s, (1 : ℕ) := Finset.sum_congr rfl fun i hi => by simp [hi]
      _ = _ := by simp
  have flip : (∑ i ∈ s, ∑ j ∈ s, g j i) = ∑ i ∈ s, ∑ j ∈ s, g i j :=
    Finset.sum_comm
  have hh := Finset.sum_le_sum (s := s) (fun i _ =>
    Finset.sum_le_sum (s := s) (fun j _ => pair i j))
  simp only [Finset.sum_add_distrib] at hh
  rw [flip, diag] at hh
  simpa only [row, two_mul, Finset.sum_const, nsmul_eq_mul, mul_one] using hh

theorem good_child_of_five {V : Type} [Fintype V] {r : V → V → Prop}
    (hr : IsOriented r) (v : V)
    (hmin : ∀ i, 5 ≤ (firstNeighbors r i).card)
    (hv : (firstNeighbors r v).card = 5) (hs : (secondNeighbors r v).card < 5) :
    ∃ a ∈ firstNeighbors r v, (firstNeighbors r a).card ≤ (secondNeighbors r a).card := by
  classical
  let F := firstNeighbors r
  let S := secondNeighbors r
  let A := F v
  let B := S v
  let K := A ∪ B
  let D (a : V) := F a ∩ A
  let L (a : V) := S a ∩ A
  let d (C : Finset V) (a : V) := (F a ∩ C).card
  have ca : A.card = 5 := hv
  have cb : B.card ≤ 4 := hs
  have mind (a : V) : 5 ≤ (F a).card := hmin a
  have mf (a b : V) : b ∈ F a ↔ r a b := by simp [F, firstNeighbors]
  have ms (a b : V) : b ∈ S a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ t, r a t ∧ r t b := by
    simp [S, secondNeighbors]
  have anti {a b : V} (ab : b ∈ F a) : a ∉ F b :=
    fun ba => hr.asymmetric ((mf a b).mp ab) ((mf b a).mp ba)
  have reach {a b j : V} (ab : b ∈ F a) (bj : j ∈ F b) : j ∈ F a ∨ j ∈ S a := by
    by_cases h : j ∈ F a
    · exact Or.inl h
    · exact Or.inr ((ms a j).mpr ⟨fun e => anti ab (e ▸ bj),
        fun e => h ((mf a j).mpr e), b, (mf a b).mp ab, (mf b j).mp bj⟩)
  have sep : Disjoint A B := Finset.disjoint_left.mpr fun j ha hb =>
    ((ms v j).mp hb).2.1 ((mf v j).mp ha)
  have closed (a : V) (ha : a ∈ A) : F a ⊆ K :=
    fun _ hj => Finset.mem_union.mpr (reach ha hj)
  have parent (b : V) (hb : b ∈ B) : ∃ a ∈ A, b ∈ F a := by
    obtain ⟨a, hva, hab⟩ := ((ms v b).mp hb).2.2
    exact ⟨a, (mf v a).mpr hva, (mf a b).mpr hab⟩
  have cap (C : Finset V) : 2 * (∑ a ∈ C, d C a) + C.card ≤ C.card * C.card :=
    capacity F (fun _ _ h => anti h) C
  have inside (a : V) (ha : a ∈ A) : d K a = (F a).card := by
    have e : F a ∩ K = F a := by
      ext z
      exact ⟨fun h => (Finset.mem_inter.mp h).1,
        fun h => Finset.mem_inter.mpr ⟨h, closed a ha h⟩⟩
    simp only [d, e]
  have parts (a : V) : d K a = d A a + d B a := by
    have ds : Disjoint (F a ∩ A) (F a ∩ B) := Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp sep (Finset.mem_inter.mp h).2 (Finset.mem_inter.mp h').2
    have eq : F a ∩ K = (F a ∩ A) ∪ (F a ∩ B) := by
      ext j
      simp only [K, Finset.mem_union, Finset.mem_inter]
      tauto
    simp only [d, eq, Finset.card_union_of_disjoint ds]
  have bbound (a : V) : d B a ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  have asum := floorSum A (d K) 5 (fun a ha => (inside a ha).symm ▸ mind a)
  rw [ca] at asum
  have capK :
      2 * ((∑ a ∈ A, d K a) + ∑ b ∈ B, d K b) + (5 + B.card) ≤
        (5 + B.card) * (5 + B.card) := by
    have eq : K.card = 5 + B.card := by
      change (A ∪ B).card = _
      rw [Finset.card_union_of_disjoint sep, ca]
    have su : (∑ j ∈ K, d K j) = (∑ j ∈ A, d K j) + ∑ j ∈ B, d K j :=
      Finset.sum_union sep
    simpa only [eq, su] using cap K
  have cap4 (h : B.card = 4) : (∑ a ∈ A, d K a) + (∑ b ∈ B, d K b) ≤ 36 := by
    have hh := capK
    rw [h] at hh
    omega
  by_contra hn
  have bad (a : V) (ha : a ∈ A) : (S a).card < (F a).card :=
    lt_of_not_ge fun h => hn ⟨a, ha, h⟩
  -- Seconds outside K reached through b are disjoint from the seconds in A.
  have cost (a : V) (ha : a ∈ A) (b : V) (hab : b ∈ F a) :
      (L a).card + 5 < (F a).card + d K b := by
    let O := F b \ K
    have dis : Disjoint (F b ∩ K) O := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2
    have eq : (F b ∩ K) ∪ O = F b := by
      ext z
      simp only [O, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have count : d K b + O.card = (F b).card := by
      change (F b ∩ K).card + O.card = _
      rw [← Finset.card_union_of_disjoint dis, eq]
    have dis' : Disjoint (L a) O := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_union_left B (Finset.mem_inter.mp h).2)
    have sub : L a ∪ O ⊆ S a := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact (Finset.mem_inter.mp h).1
      · obtain ⟨hb, hk⟩ := Finset.mem_sdiff.mp h
        exact (reach hab hb).resolve_left fun hf => hk (closed a ha hf)
    have le := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis'] at le
    have hm := mind b
    have hh := bad a ha
    omega
  have targets {a b : V} (ab : b ∈ F a) : D b ⊆ D a ∪ L a := by
    intro z hz
    obtain ⟨hb, hA⟩ := Finset.mem_inter.mp hz
    rcases reach ab hb with h | h
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h, hA⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, hA⟩)
  have pos (a : V) (ha : a ∈ A) : 1 ≤ d A a := by
    have := parts a
    have := inside a ha
    have := bbound a
    have := mind a
    omega
  have full (a : V) (ha : a ∈ A) (h1 : d A a = 1) :
      B ⊆ F a ∧ (F a).card = 5 ∧ B.card = 4 := by
    have hp := parts a
    have hi := inside a ha
    have hb := bbound a
    have hm := mind a
    have eq : F a ∩ B = B :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (show B.card ≤ d B a by omega)
    exact ⟨fun j hj => (Finset.mem_inter.mp (eq.symm ▸ hj)).1, by omega, by omega⟩
  have two (a : V) (ha : a ∈ A) : 2 ≤ d A a := by
    by_contra! hsmall
    have pa := pos a ha
    have one : d A a = 1 := by omega
    obtain ⟨allB, sizeA, four⟩ := full a ha one
    have budget := cap4 four
    obtain ⟨b, hb, low⟩ : ∃ b ∈ B, d K b ≤ 2 := by
      by_contra! h
      have hh := floorSum B (d K) 3 (fun j hj => h j hj)
      rw [four] at hh
      omega
    have light (p : V) (hp : p ∈ A) (h1 : d A p = 1) : (L p).card ≤ 1 := by
      obtain ⟨hit, size, _⟩ := full p hp h1
      have := cost p hp b (hit hb)
      omega
    -- A unique internal successor is itself of internal degree one, and its
    -- internal successors exhaust the parent's internal seconds.
    have step {p z : V} (hp : p ∈ A) (h1 : d A p = 1) (hz : z ∈ D p) :
        d A z = 1 ∧ D z = L p := by
      obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (show (D p).card = 1 from h1)
      have ezt : z = t := by simpa [ht] using hz
      have sub : D z ⊆ L p := by
        intro j hj
        rcases Finset.mem_union.mp (targets (Finset.mem_inter.mp hz).1 hj) with hin | hin
        · have ej : j = t := by simpa [ht] using hin
          have ejz := ej.trans ezt.symm
          subst j
          exact (hr.loopless z ((mf z z).mp (Finset.mem_inter.mp hj).1)).elim
        · exact hin
      have le : d A z ≤ (L p).card := Finset.card_le_card sub
      have lo := pos z (Finset.mem_inter.mp hz).2
      have hi := light p hp h1
      exact ⟨by omega, Finset.eq_of_subset_of_card_le sub (show (L p).card ≤ d A z by omega)⟩
    obtain ⟨u, eu⟩ := Finset.card_eq_one.mp (show (D a).card = 1 from one)
    have hu : u ∈ D a := by simp [eu]
    obtain ⟨uone, ueq⟩ := step ha one hu
    have llen : (L a).card = 1 := by rw [← ueq]; exact uone
    obtain ⟨q, hq, sparse⟩ : ∃ q ∈ B, d B q ≤ 1 := by
      by_contra! h
      have hh := floorSum B (d B) 2 (fun j hj => h j hj)
      have hc := cap B
      rw [four] at hh hc
      omega
    have hc := cost a ha q (allB hq)
    have hp := parts q
    have nonempty : 0 < (D q).card := show 0 < d A q by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp nonempty
    have zone : d A z = 1 := by
      rcases Finset.mem_union.mp (targets (allB hq) hz) with h | h
      · exact (step ha one h).1
      · rw [← ueq] at h
        exact (step (Finset.mem_inter.mp hu).2 uone h).1
    exact anti ((full z (Finset.mem_inter.mp hz).2 zone).1 hq) (Finset.mem_inter.mp hz).1
  have reg (a : V) (ha : a ∈ A) : d A a = 2 := by
    have hh := two a ha
    by_contra he
    have hl := strictFloorSum A (d A) 2 two a ha (by omega)
    have hc := cap A
    rw [ca] at hl hc
    omega
  have seconds (a : V) (ha : a ∈ A) : 2 ≤ (L a).card := by
    have hc : (D a).card = 2 := reg a ha
    obtain ⟨t, ht, hz⟩ : ∃ t ∈ D a, d (D a) t = 0 := by
      by_contra! h
      have hh := floorSum (D a) (d (D a)) 1 (fun j hj => by have := h j hj; omega)
      have hb := cap (D a)
      rw [hc] at hh hb
      omega
    have sub : D t ⊆ L a := by
      intro j hj
      rcases Finset.mem_union.mp (targets (Finset.mem_inter.mp ht).1 hj) with h | h
      · have hp : 0 < d (D a) t := Finset.card_pos.mpr
          ⟨j, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hj).1, h⟩⟩
        omega
      · exact h
    have le : d A t ≤ (L a).card := Finset.card_le_card sub
    exact (two t (Finset.mem_inter.mp ht).2).trans le
  have six (a : V) (ha : a ∈ A) : (F a).card ≤ 6 := by
    have := reg a ha
    have := bbound a
    have := inside a ha
    have := parts a
    omega
  have bmin (b : V) (hb : b ∈ B) : 2 ≤ d K b := by
    obtain ⟨a, ha, ab⟩ := parent b hb
    have := cost a ha b ab
    have := seconds a ha
    have := six a ha
    omega
  have bsum := floorSum B (d K) 2 bmin
  have four : B.card = 4 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    have := parts a
    have := inside a ha
    have := mind a
    have := reg a ha
    have := bbound a
    by_contra hn4
    have eq : B.card = 3 := by omega
    rw [eq] at capK bsum
    omega
  have budget := cap4 four
  rw [four] at bsum
  obtain ⟨a, ha, five⟩ : ∃ a ∈ A, (F a).card = 5 := by
    by_contra! h
    have hh := floorSum A (d K) 6 (fun j hj => by
      rw [inside j hj]
      have := h j hj
      have := mind j
      omega)
    rw [ca] at hh
    omega
  have more : 25 < ∑ i ∈ A, d K i := by
    by_cases h : ∃ c ∈ A, 5 < (F c).card
    · obtain ⟨c, hc, large⟩ := h
      have hh := strictFloorSum A (d K) 5 (fun j hj => by rw [inside j hj]; exact mind j)
        c hc (by rwa [inside c hc])
      simpa only [ca] using hh
    · have hh := floorSum B (d K) 3 (fun b hb => by
        obtain ⟨c, hc, hcb⟩ := parent b hb
        have le : (F c).card ≤ 5 := le_of_not_gt fun hlt => h ⟨c, hc, hlt⟩
        have := cost c hc b hcb
        have := seconds c hc
        omega)
      rw [four] at hh
      omega
  have three : (F a ∩ B).card = 3 := by
    change d B a = 3
    have := parts a
    have := inside a ha
    have := reg a ha
    omega
  have lower (b : V) (hb : b ∈ B) :
      2 + (if b ∈ F a ∩ B then 1 else 0) ≤ d K b := by
    split_ifs with he
    · have := cost a ha b (Finset.mem_inter.mp he).1
      have := seconds a ha
      omega
    · simpa using bmin b hb
  have he : B.filter (fun b => b ∈ F a ∩ B) = F a ∩ B := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_inter]
    tauto
  have last := Finset.sum_le_sum lower
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, he, Finset.sum_const,
    nsmul_eq_mul, mul_one, four, three] at last
  omega

end FiveCone
```
