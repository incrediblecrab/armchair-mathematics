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


open Classical

def regDouble {V : Type} (G : SimpleGraph V) (fill : V → Prop) :
    SimpleGraph (Bool × V) where
  Adj a b := (a.1 = b.1 ∧ G.Adj a.2 b.2) ∨
    (a.1 ≠ b.1 ∧ a.2 = b.2 ∧ fill a.2)
  symm := ⟨by
    rintro a b (⟨h, e⟩ | ⟨h, e, f⟩)
    · exact Or.inl ⟨h.symm, e.symm⟩
    · exact Or.inr ⟨Ne.symm h, e.symm, e ▸ f⟩⟩
  loopless := ⟨by intro a; simp⟩

theorem regDouble_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    (fill : V → Prop) (b : Bool) (v : V) :
    (regDouble G fill).degree (b, v) =
      G.degree v + (if fill v then 1 else 0) := by
  classical
  let s := (G.neighborFinset v).map (Function.Embedding.sectR b V)
  have hs (c : Bool) (w : V) : (c, w) ∈ s ↔ b = c ∧ G.Adj v w := by
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := Finset.mem_map.mp h
      change (b, x) = (c, w) at e
      cases e
      exact ⟨rfl, (G.mem_neighborFinset v _).mp hx⟩
    · rintro ⟨rfl, h⟩
      exact Finset.mem_map.mpr ⟨w, (G.mem_neighborFinset v w).mpr h, rfl⟩
  have hn : (!b, v) ∉ s := by rw [hs]; cases b <;> simp
  by_cases hv : fill v
  · have he : (regDouble G fill).neighborFinset (b, v) = insert (!b, v) s := by
      ext ⟨c, w⟩
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, hs]
      change (b = c ∧ G.Adj v w ∨ b ≠ c ∧ v = w ∧ fill v) ↔ _
      cases b <;> cases c <;> simp [hv, eq_comm]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he, Finset.card_insert_of_notMem hn]
    simp [s, hv, SimpleGraph.card_neighborFinset_eq_degree]
  · have he : (regDouble G fill).neighborFinset (b, v) = s := by
      ext ⟨c, w⟩
      rw [SimpleGraph.mem_neighborFinset, hs]
      change (b = c ∧ G.Adj v w ∨ b ≠ c ∧ v = w ∧ fill v) ↔ _
      simp [hv]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, he]
    simp [s, hv, SimpleGraph.card_neighborFinset_eq_degree]

theorem regDouble_cliqueFree {V : Type} (G : SimpleGraph V) (fill : V → Prop)
    {r : ℕ} (hr : 3 ≤ r) (hg : G.CliqueFree r) : (regDouble G fill).CliqueFree r := by
  classical
  intro s hc
  have cross {x y : Bool × V} (e : (regDouble G fill).Adj x y) (h : x.1 ≠ y.1) :
      x.2 = y.2 := by
    rcases e with e | e
    · exact (h e.1).elim
    · exact e.2.1
  have layer (x : Bool × V) (hx : x ∈ s) (y : Bool × V) (hy : y ∈ s) :
      x.1 = y.1 := by
    by_contra h
    have hxy : x ≠ y := fun e => h (congrArg Prod.fst e)
    have h₂ := cross (hc.isClique hx hy hxy) h
    have hlt : ({x, y} : Finset _).card < s.card := by
      simpa [hxy, hc.card_eq] using (show 2 < r by omega)
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    by_cases hzx : z.1 = x.1
    · have hzy : z.1 ≠ y.1 := fun e => h (hzx.symm.trans e)
      have e := cross (hc.isClique hz hy hz'.2) hzy
      exact hz'.1 (Prod.ext hzx (e.trans h₂.symm))
    · have aux (a b c : Bool) : a ≠ b → c ≠ a → c = b := by
        cases a <;> cases b <;> cases c <;> decide
      have e := cross (hc.isClique hz hx hz'.1) hzx
      exact hz'.2 (Prod.ext (aux _ _ _ h hzx) (e.trans h₂))
  apply hg (s.image Prod.snd)
  constructor
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have e := hc.isClique hx hy (fun eq => hab (congrArg Prod.snd eq))
    rcases e with e | e
    · exact e.2
    · exact (e.1 (layer x hx y hy)).elim
  · rw [Finset.card_image_of_injOn, hc.card_eq]
    intro x hx y hy e
    exact Prod.ext (layer x hx y hy) e

theorem regDouble_card_le {V : Type} [Fintype V] (G : SimpleGraph V)
    (fill : V → Prop) (s : Finset (Bool × V)) (hs : (regDouble G fill).IsIndepSet ↑s) :
    s.card ≤ 2 * G.indepNum := by
  classical
  let slice (b : Bool) := s.filter (fun x => x.1 = b)
  have hslice (b : Bool) : (slice b).card ≤ G.indepNum := by
    let u := (slice b).image Prod.snd
    have hi : G.IsIndepSet ↑u := by
      intro a ha c hc hne hadj
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨hxs, hxb⟩ := Finset.mem_filter.mp hx
      obtain ⟨hys, hyb⟩ := Finset.mem_filter.mp hy
      exact hs hxs hys (fun e => hne (congrArg Prod.snd e))
        (Or.inl ⟨hxb.trans hyb.symm, hadj⟩)
    have hinj : Set.InjOn Prod.snd (↑(slice b) : Set (Bool × V)) := by
      intro x hx y hy e
      exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) e
    simpa [u, Finset.card_image_of_injOn hinj] using hi.card_le_indepNum
  have hsplit : s = slice false ∪ slice true := by
    ext x
    cases h : x.1 <;> simp [slice, h]
  calc
    s.card = (slice false ∪ slice true).card := congrArg Finset.card hsplit
    _ ≤ (slice false).card + (slice true).card := by apply Finset.card_union_le
    _ ≤ 2 * G.indepNum := by have := hslice false; have := hslice true; omega

theorem regDouble_indepNum {V : Type} [Fintype V] (G : SimpleGraph V)
    (fill : V → Prop) : (regDouble G fill).indepNum ≤ 2 * G.indepNum := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, (regDouble G fill).IsNIndepSet (regDouble G fill).indepNum t :=
    SimpleGraph.exists_isNIndepSet_indepNum
  rw [← ht.card_eq]
  exact regDouble_card_le G fill t ht.isIndepSet

theorem regularizeWithDeficit (r D : ℕ) (hr : 3 ≤ r) (t : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree r →
      (∀ v, G.degree v ≤ D) → (∀ v, D ≤ G.degree v + t) →
      ∃ (W : Type) (_ : Fintype W) (J : SimpleGraph W) (k : ℕ),
        0 < k ∧ Fintype.card W = k * Fintype.card V ∧
        J.indepNum ≤ k * G.indepNum ∧ J.CliqueFree r ∧ ∀ w, J.degree w = D := by
  classical
  induction t with
  | zero =>
    intro V i G hg hmax hmin
    exact ⟨V, i, G, 1, by decide, by simp, by simp, hg,
      fun v => by have := hmin v; have := hmax v; omega⟩
  | succ t ih =>
    intro V i G hg hmax hmin
    let H := regDouble G (fun v => G.degree v < D)
    have hb (p : Bool × V) : H.degree p ≤ D ∧ D ≤ H.degree p + t := by
      obtain ⟨b,v⟩ := p
      simp only [H, regDouble_degree]
      have := hmax v
      have := hmin v
      split <;> omega
    obtain ⟨W, fw, J, k, hk, hcard, hind, hfree, hreg⟩ :=
      ih (Bool × V) H (regDouble_cliqueFree G _ hr hg)
        (fun p => (hb p).1) (fun p => (hb p).2)
    refine ⟨W, fw, J, k * 2, by omega, ?_, ?_, hfree, hreg⟩
    · simpa [Fintype.card_prod, Nat.mul_assoc] using hcard
    · calc
        J.indepNum ≤ k * H.indepNum := hind
        _ ≤ k * (2 * G.indepNum) := Nat.mul_le_mul_left _ (regDouble_indepNum G _)
        _ = _ := (Nat.mul_assoc ..).symm

theorem degreeMass {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : (Fintype.card V : ℝ) ≠ 0) :
    ∑ v, (G.degree v : ℝ) = averageDegree G * (Fintype.card V : ℝ) := by
  classical
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  exact (div_mul_cancel₀ _ hn).symm

theorem lowCore {V : Type} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (hg : G.CliqueFree r) (hd : 2 ≤ averageDegree G) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      H.CliqueFree r ∧ H.indepNum ≤ G.indepNum ∧
      (Fintype.card V : ℝ) ≤ 2 * (Fintype.card W : ℝ) ∧
      ∀ w, H.degree w ≤ ⌊2 * averageDegree G⌋₊ := by
  classical
  let d := averageDegree G
  let D := ⌊2 * d⌋₊
  let s := Finset.univ.filter (fun v => G.degree v ≤ D)
  let bad := Finset.univ.filter (fun v => ¬ G.degree v ≤ D)
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    intro he
    have : averageDegree G = 0 := by simp [averageDegree, he]
    linarith
  have hcover : (Finset.univ : Finset V) = s ∪ bad := by
    ext v
    by_cases h : G.degree v ≤ D <;> simp [s, bad, h] <;> omega
  have htotal : (Fintype.card V : ℝ) ≤ (s.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast (show Fintype.card V ≤ s.card + bad.card from
      calc
        Fintype.card V = (s ∪ bad).card := by rw [← hcover, Finset.card_univ]
        _ ≤ _ := Finset.card_union_le _ _)
  have hmass : (bad.card : ℝ) * (2*d) ≤ d * (Fintype.card V : ℝ) := calc
    _ = ∑ _v ∈ bad, 2*d := by simp [nsmul_eq_mul]
    _ ≤ ∑ v ∈ bad, (G.degree v : ℝ) := by
      apply Finset.sum_le_sum
      intro v hv
      have hnext : D + 1 ≤ G.degree v := by
        have := (Finset.mem_filter.mp hv).2
        omega
      exact (Nat.lt_floor_add_one (2*d)).le.trans (by exact_mod_cast hnext)
    _ ≤ ∑ v, (G.degree v : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = _ := degreeMass G hn
  have hdpos : 0 < d := by dsimp [d]; linarith
  have hbad : 2 * (bad.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    by_contra! h
    nlinarith only [hmass, mul_pos (sub_pos.mpr h) hdpos]
  let H := G.induce (↑s : Set V)
  let e : ↥s ↪ V := Function.Embedding.subtype _
  refine ⟨↥s, inferInstance, H, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply hg (t.map e)
    constructor
    · intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hb
      exact ht.isClique hu hw (fun h => hab (congrArg e h))
    · simpa using ht.card_eq
  · obtain ⟨t, ht⟩ : ∃ t, H.IsNIndepSet H.indepNum t := SimpleGraph.exists_isNIndepSet_indepNum
    have hi : G.IsIndepSet ↑(t.map e) := by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hb
      exact ht.isIndepSet hu hw (fun h => hab (congrArg e h))
    simpa [ht.card_eq] using hi.card_le_indepNum
  · simp only [Fintype.card_coe]
    linarith
  · intro w
    have hw : G.degree w.val ≤ D := (Finset.mem_filter.mp w.property).2
    apply le_trans _ hw
    rw [← H.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro x hx
      exact (G.mem_neighborFinset _ _).mpr ((H.mem_neighborFinset _ _).mp hx)
    · exact Subtype.val_injective.injOn

theorem quarterTransfer {n m d D c : ℝ} (hc : 0 < c) (hm : 0 ≤ m)
    (hn : n ≤ 2*m) (hd : 2 ≤ d) (hl : d ≤ D) (hu : D ≤ 2*d) :
    c / 4 * n * Real.log d / d ≤ c * m * Real.log D / D := by
  have hd' : 0 < d := by linarith
  have hD' : 0 < D := by linarith
  have hlog : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg (by linarith)
  have hmono := Real.log_le_log hd' hl
  calc
    _ ≤ c / 4 * (2*m) * Real.log D / d := by gcongr
    _ = c * m * Real.log D / (2*d) := by
      field_simp [hd'.ne'] <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hc.le hm) hlogD) hD' hu

theorem regularAverage {V : Type} [Fintype V] (G : SimpleGraph V) {D : ℕ}
    (hj : ∀ v, G.degree v = D) (hn : (Fintype.card V : ℝ) ≠ 0) :
    averageDegree G = (D : ℝ) := by
  classical
  apply mul_right_cancel₀ hn
  rw [← degreeMass G hn]
  simp [hj, nsmul_eq_mul, mul_comm]

def RegularBound (r : ℕ) (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (D : ℕ),
    (∀ v, G.degree v = D) → G.CliqueFree r → 2 ≤ averageDegree G →
      c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
        (G.indepNum : ℝ)

theorem regularToAll {r : ℕ} (hr : 3 ≤ r) {c : ℝ} (hc : 0 < c)
    (hreg : RegularBound r c) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hg : G.CliqueFree r) (hd : 2 ≤ averageDegree G) :
    c / 4 * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
      (G.indepNum : ℝ) := by
  classical
  let d := averageDegree G
  let D := ⌊2*d⌋₊
  have hn : 0 < (Fintype.card V : ℝ) := by
    by_contra! h
    have he : (Fintype.card V : ℝ) = 0 := le_antisymm h (by positivity)
    have : averageDegree G = 0 := by simp [averageDegree, he]
    linarith
  obtain ⟨U, fu, H, hfree, hInd, hsize, hmax⟩ := lowCore G hg hd
  letI : Fintype U := fu
  obtain ⟨W, fw, J, k, hk, hcard, hind, hf, hj⟩ :=
    regularizeWithDeficit r D hr D U H hfree hmax (by intro v; omega)
  letI : Fintype W := fw
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcard' : (Fintype.card W : ℝ) = (k : ℝ) * (Fintype.card U : ℝ) := by
    exact_mod_cast hcard
  have hU : 0 < (Fintype.card U : ℝ) := by linarith
  have hW : 0 < (Fintype.card W : ℝ) := by rw [hcard']; exact mul_pos hK hU
  change 2 ≤ d at hd
  have hlo : d ≤ (D : ℝ) := by
    have h := Nat.lt_floor_add_one (2*d)
    change 2*d < (D : ℝ) + 1 at h
    linarith
  have hup : (D : ℝ) ≤ 2*d := Nat.floor_le (by linarith)
  have hav := regularAverage J hj hW.ne'
  have hb := hreg W J D hj hf (by rw [hav]; linarith)
  rw [hav, hcard'] at hb
  have hind' : (J.indepNum : ℝ) ≤ (k : ℝ) * (H.indepNum : ℝ) := by exact_mod_cast hind
  have hscaled :
      (k : ℝ) * (c * (Fintype.card U : ℝ) * Real.log (D : ℝ) / (D : ℝ)) ≤
        (k : ℝ) * (H.indepNum : ℝ) := calc
    _ = c * ((k : ℝ) * (Fintype.card U : ℝ)) * Real.log (D : ℝ) / (D : ℝ) := by ring
    _ ≤ _ := hb.trans hind'
  have hbound : c * (Fintype.card U : ℝ) * Real.log (D : ℝ) / (D : ℝ) ≤
      (H.indepNum : ℝ) :=
    le_of_not_gt (fun h => (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_left h hK))
  exact (quarterTransfer hc hU.le hsize hd hlo hup).trans
    (hbound.trans (by exact_mod_cast hInd))

theorem smallCliqueFree {V : Type} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (hr : r ≤ 2) (hg : G.CliqueFree r) : ¬ 2 ≤ averageDegree G := by
  classical
  have hf : G.CliqueFree 2 := SimpleGraph.CliqueFree.mono hr hg
  have he (u v : V) : ¬ G.Adj u v := by
    intro huv
    have hne : u ≠ v := huv.ne
    apply hf {u,v}
    constructor
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hab rfl).elim
    · simp [hne]
  have hzero (v : V) : G.degree v = 0 := by
    have hempty : G.neighborFinset v = ∅ := by
      ext w
      simp [SimpleGraph.mem_neighborFinset, he]
    rw [← G.card_neighborFinset_eq_degree, hempty, Finset.card_empty]
  have hav : averageDegree G = 0 := by
    by_cases hn : (Fintype.card V : ℝ) = 0
    · simp [averageDegree, hn]
    · simpa using regularAverage G hzero hn
  norm_num [hav]

theorem iff_regular : P ↔ ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, 0 < c ∧ RegularBound r c := by
  constructor
  · intro h r _
    obtain ⟨c, hc, hh⟩ := h r
    refine ⟨c, hc, ?_⟩
    intro V i G D hj hg hd
    exact hh V G hg hd
  · intro h r
    by_cases hr : 3 ≤ r
    · obtain ⟨c, hc, hh⟩ := h r hr
      refine ⟨c/4, by positivity, ?_⟩
      intro V i G hg hd
      exact regularToAll hr hc hh V G hg hd
    · refine ⟨1, by norm_num, ?_⟩
      intro V i G hg hd
      exact (smallCliqueFree G (by omega) hg hd).elim



end Problem
