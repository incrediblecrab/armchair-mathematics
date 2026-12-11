import HeTree.MultiMove
import HeTree.Referee

/-! # He's Theorem 2: the greedy breadth-first tree minimises the distance spectral radius for a prescribed degree multiset (Goubko's Conjecture 1) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace HeTree

open Finset Matrix

section GreedyTree

/-! ### The greedy breadth-first tree (Goubko's construction, as described by He on page 1)

"one starts with a root of largest degree and processes the vertices in queue order.  A vertex
receives its children as a consecutive block, assigned the largest remaining degrees in weakly
decreasing order.  The block length is the vertex's degree at the root and one less than its
degree elsewhere."  With the prescribed degrees listed in weakly decreasing order
`d 0 ≥ d 1 ≥ ⋯ ≥ d (n-1)` and the vertices labelled by their queue positions, vertex `k` has
`d 0` child slots if `k = 0` and `d k - 1` otherwise; the first `i` vertices have `gC d i` slots
in total, and the vertex in position `j ≥ 1` fills slot `j` (slots are numbered from 1, the root
being position 0), so its parent is the first `i` with `j ≤ gC d (i + 1)`, i.e. the number of
`i < n` with `gC d (i + 1) < j`. -/

/-- the number of child slots of the first `i` vertices of the queue -/
def gC (d : ℕ → ℕ) (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, (d k - if k = 0 then 0 else 1)

/-- the queue position of the parent of the vertex in queue position `j ≥ 1` -/
def gPar (n : ℕ) (d : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => gC d (i + 1) < j).card

/-- The greedy breadth-first tree of the weakly decreasing degree list `d 0 ≥ ⋯ ≥ d (n-1)`, on
`Fin n` in queue labels: `j ≥ 1` is joined to its parent `gPar n d j`. -/
def greedyTree (n : ℕ) (d : ℕ → ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val ≠ 0 ∧ b.val = gPar n d a.val) ∨ (b.val ≠ 0 ∧ a.val = gPar n d b.val))
  symm := by
    have key : ∀ a b : Fin n,
        (a ≠ b ∧ ((a.val ≠ 0 ∧ b.val = gPar n d a.val) ∨ (b.val ≠ 0 ∧ a.val = gPar n d b.val))) →
        (b ≠ a ∧ ((b.val ≠ 0 ∧ a.val = gPar n d b.val) ∨ (a.val ≠ 0 ∧ b.val = gPar n d a.val))) := by
      rintro a b ⟨hne, h | h⟩
      · exact ⟨hne.symm, Or.inr h⟩
      · exact ⟨hne.symm, Or.inl h⟩
    first
      | exact ⟨key⟩
      | exact fun a b h => key a b h
  loopless := by
    first
      | exact ⟨fun a h => h.1 rfl⟩
      | exact fun a h => h.1 rfl

/-- The degree multiset of a graph on `Fin n`: the multiset of the sizes of the neighbour sets. -/
noncomputable def degMS {n : ℕ} (T : SimpleGraph (Fin n)) : Multiset ℕ :=
  (Finset.univ : Finset (Fin n)).val.map fun v => (T.neighborSet v).ncard

theorem gC_mono (d : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) : gC d i ≤ gC d j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem ms_comp {n : ℕ} (f : Fin n → ℕ) (σ : Fin n ≃ Fin n) :
    (Finset.univ : Finset (Fin n)).val.map (fun a => f (σ a))
      = (Finset.univ : Finset (Fin n)).val.map f := by
  have e : (fun a => f (σ a)) = f ∘ σ := rfl
  rw [e, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem degMS_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (φ : G ≃g H) : degMS H = degMS G := by
  unfold degMS
  rw [← ms_comp (fun a => (H.neighborSet a).ncard) φ.toEquiv]
  exact Multiset.map_congr rfl (fun a _ => Referee.iso_ncard_neighborSet φ a)

/-- The listing `pos` maps the vertices listed before position `k` onto `{0, …, k-1}`. -/
theorem img_range {n : ℕ} (pos : Fin n → ℕ) (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n)
    {k : ℕ} (hk : k ≤ n) : (univ.filter fun b : Fin n => pos b < k).image pos = Finset.range k := by
  have hsurj : ∀ j, j < n → ∃ b, pos b = j := by
    intro j hj
    have hφ : Function.Injective (fun a : Fin n => (⟨pos a, hlt a⟩ : Fin n)) := by
      intro a b hab
      exact hinj (congrArg Fin.val hab)
    obtain ⟨b, hb⟩ := (Finite.injective_iff_surjective.mp hφ) ⟨j, hj⟩
    exact ⟨b, congrArg Fin.val hb⟩
  ext j
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro hj
    obtain ⟨b, hb⟩ := hsurj j (by omega)
    exact ⟨b, by omega, hb⟩

/-- **Sorted lists of one multiset agree.**  If `g` is nonincreasing along the listing `pos` and
`d` is nonincreasing on `{0, …, n-1}`, and they have the same multiset of values, then
`g a = d (pos a)`. -/
theorem deg_eq_of_antitone {n : ℕ} (g : Fin n → ℕ) (d : ℕ → ℕ) (pos : Fin n → ℕ)
    (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n)
    (hg : ∀ a b, pos a < pos b → g b ≤ g a) (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (hms : (Finset.univ : Finset (Fin n)).val.map g = (Multiset.range n).map d) (a : Fin n) :
    g a = d (pos a) := by
  have hcnt : ∀ t, (univ.filter fun b : Fin n => t ≤ g b).card
      = ((Finset.range n).filter fun k => t ≤ d k).card := by
    intro t
    have h := congrArg (Multiset.countP (fun m => t ≤ m)) hms
    rw [Multiset.countP_map, Multiset.countP_map] at h
    exact h
  have key1 : ∀ t, t ≤ g a ↔ pos a < (univ.filter fun b : Fin n => t ≤ g b).card := by
    intro t
    constructor
    · intro ht
      have hsub : (univ.filter fun b : Fin n => pos b < pos a + 1)
          ⊆ univ.filter fun b : Fin n => t ≤ g b := by
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        rcases Nat.lt_or_ge (pos b) (pos a) with h | h
        · exact le_trans ht (hg b a h)
        · have hb' : b = a := hinj (show pos b = pos a by omega)
          rw [hb']
          exact ht
      have hc := Finset.card_le_card hsub
      rw [count_lt pos hinj hlt (show pos a + 1 ≤ n by have := hlt a; omega)] at hc
      omega
    · intro hcard
      by_contra ht
      push_neg at ht
      have hsub : (univ.filter fun b : Fin n => t ≤ g b)
          ⊆ univ.filter fun b : Fin n => pos b < pos a := by
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        by_contra hcon
        push_neg at hcon
        rcases Nat.eq_or_lt_of_le hcon with h | h
        · have hb' : a = b := hinj h
          rw [← hb'] at hb
          omega
        · have := hg a b h
          omega
      have hc := Finset.card_le_card hsub
      rw [count_lt pos hinj hlt (le_of_lt (hlt a))] at hc
      omega
  have key2 : ∀ t k, k < n →
      (t ≤ d k ↔ k < ((Finset.range n).filter fun i => t ≤ d i).card) := by
    intro t k hk
    constructor
    · intro ht
      have hsub : Finset.range (k + 1) ⊆ (Finset.range n).filter fun i => t ≤ d i := by
        intro i hi
        simp only [mem_filter, mem_range] at hi ⊢
        exact ⟨by omega, le_trans ht (hd i k (by omega) hk)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      omega
    · intro hcard
      by_contra ht
      push_neg at ht
      have hsub : ((Finset.range n).filter fun i => t ≤ d i) ⊆ Finset.range k := by
        intro i hi
        simp only [mem_filter, mem_range] at hi ⊢
        by_contra hcon
        push_neg at hcon
        have := hd k i hcon hi.1
        omega
      have hc := Finset.card_le_card hsub
      rw [Finset.card_range] at hc
      omega
  apply le_antisymm
  · have h1 := (key1 (g a)).mp le_rfl
    rw [hcnt] at h1
    exact (key2 (g a) (pos a) (hlt a)).mpr h1
  · have h1 := (key2 (d (pos a)) (pos a) (hlt a)).mp le_rfl
    rw [← hcnt] at h1
    exact (key1 (d (pos a))).mpr h1

/-- In a rooted tree, the degree is the number of children plus one for the parent away from
the root (copied from the proof of `iso_of_order` in HeTree/Iso.lean). -/
theorem deg_children {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (r : Fin n) (par : Fin n → Fin n)
    (hpar : ∀ a, a ≠ r → T.Adj a (par a) ∧ T.dist r a = T.dist r (par a) + 1) (w : Fin n) :
    T.degree w = (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card
      + (if w = r then 0 else 1) := by
  have hcomm : ∀ a b : Fin n, T.dist a b = T.dist b a := fun a b => SimpleGraph.dist_comm
  have hchild : ∀ w b, T.Adj w b → T.dist r b = T.dist r w + 1 → b ≠ r ∧ par b = w := by
    intro w b hwb hd
    have hbr : b ≠ r := by
      intro h
      rw [h, SimpleGraph.dist_self] at hd
      omega
    refine ⟨hbr, ?_⟩
    obtain ⟨h1, h2⟩ := hpar b hbr
    have h3 := hcomm (par b) r
    have h4 := hcomm b r
    have h5 := hcomm w r
    have e1 : T.dist (par b) r + 1 = T.dist b r := by omega
    have e2 : T.dist w r + 1 = T.dist b r := by omega
    exact closer_unique hT h1 hwb.symm e1 e2
  -- degree = number of children, plus one for the parent away from the root
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hw : w = r
  · rw [if_pos hw, add_zero]
    refine congrArg Finset.card ?_
    ext b
    simp only [SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, true_and]
    constructor
    · intro hwb
      have h1 := adj_dist hT hwb r
      have h2 : T.dist w r = 0 := by rw [hw]; exact SimpleGraph.dist_self
      have h3 := hcomm r b
      have h4 := hcomm r w
      exact hchild w b hwb (by omega)
    · rintro ⟨hbr, hpb⟩
      have h1 := (hpar b hbr).1
      rw [hpb] at h1
      exact h1.symm
  · rw [if_neg hw]
    have hset : T.neighborFinset w
        = insert (par w) (univ.filter fun b : Fin n => b ≠ r ∧ par b = w) := by
      ext b
      simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_filter, mem_univ, true_and]
      constructor
      · intro hwb
        obtain ⟨hw1, hw2⟩ := hpar w hw
        have h3 := hcomm r b
        have h4 := hcomm r w
        have h5 := hcomm r (par w)
        rcases adj_dist hT hwb r with h | h
        · left
          have e1 : T.dist b r + 1 = T.dist w r := by omega
          have e2 : T.dist (par w) r + 1 = T.dist w r := by omega
          exact closer_unique hT hwb hw1 e1 e2
        · right
          exact hchild w b hwb (by omega)
      · rintro (h | ⟨hbr, hpb⟩)
        · rw [h]; exact (hpar w hw).1
        · have h1 := (hpar b hbr).1
          rw [hpb] at h1
          exact h1.symm
    have hnot : par w ∉ univ.filter fun b : Fin n => b ≠ r ∧ par b = w := by
      simp only [mem_filter, mem_univ, true_and, not_and]
      intro hpr hpp'
      have h1 := (hpar w hw).2
      have h2 := (hpar (par w) hpr).2
      rw [hpp'] at h2
      omega
    rw [hset, Finset.card_insert_of_notMem hnot]

/-- **The counting step of He's proof of Theorem 2**: in a breadth-first listing whose child
counts are `d (pos w)` at the root and `d (pos w) - 1` elsewhere, the parent of the vertex in
position `j ≥ 1` is in position `gPar n d j`. -/
theorem parent_pos {n : ℕ} (d : ℕ → ℕ) (r : Fin n) (par : Fin n → Fin n)
    (pos : Fin n → ℕ) (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n) (h0 : pos r = 0)
    (hpp : ∀ a, a ≠ r → pos (par a) < pos a)
    (hmono : ∀ a b, a ≠ r → b ≠ r → pos a < pos b → pos (par a) ≤ pos (par b))
    (hc : ∀ w, (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card
      = d (pos w) - (if pos w = 0 then 0 else 1))
    (a : Fin n) (ha : a ≠ r) : pos (par a) = gPar n d (pos a) := by
  -- the number of non-root vertices whose parent is listed before position `k`
  have hN : ∀ k : ℕ, (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < k).card
      = ∑ w ∈ univ.filter (fun w : Fin n => pos w < k),
        (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card := by
    intro k
    have hfib := Finset.card_eq_sum_card_fiberwise (f := par)
      (s := univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < k)
      (t := univ.filter fun w : Fin n => pos w < k)
      (fun b hb => by
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, mem_filter, mem_univ,
          true_and] at hb ⊢
        exact hb.2)
    rw [hfib]
    refine Finset.sum_congr rfl fun w hw => ?_
    refine congrArg Finset.card ?_
    ext b
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2]; exact hw⟩, h2⟩
  have hS : ∀ k : ℕ, k ≤ n → (univ.filter fun w : Fin n => pos w < k).card = k :=
    fun k hk => count_lt pos hinj hlt hk
  have hposr : ∀ b, pos b = 0 → b = r := fun b h => hinj (h.trans h0.symm)
  have hi := hpp a ha
  have han := hlt a
  -- lower bound: the root and all vertices with an earlier parent come before `a`
  have hlow : (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a)).card + 1
      ≤ pos a := by
    have hsub : insert r (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a))
        ⊆ univ.filter fun b : Fin n => pos b < pos a := by
      intro b hb
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
      rcases hb with hbr | ⟨hbr, hb2⟩
      · rw [hbr]; omega
      · by_contra hcon
        have hle : pos a ≤ pos b := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt'
        · have e : pos (par a) = pos (par b) := by rw [hinj heq]
          omega
        · have h1 := hmono a b ha hbr hlt'
          omega
    have hnot : r ∉ univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hS (pos a) (by omega)] at hcard
    exact hcard
  -- upper bound: everything up to `a` is the root or has parent at most the parent of `a`
  have hupp : pos a
      ≤ (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) + 1).card := by
    have hsub : (univ.filter fun b : Fin n => pos b < pos a + 1)
        ⊆ insert r (univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) + 1) := by
      intro b hb
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hb ⊢
      by_cases hbr : b = r
      · exact Or.inl hbr
      · refine Or.inr ⟨hbr, ?_⟩
        have hle : pos b ≤ pos a := by omega
        rcases Nat.eq_or_lt_of_le hle with heq | hlt'
        · have e : pos (par b) = pos (par a) := by rw [hinj heq]
          omega
        · have h1 := hmono b a hbr ha hlt'
          omega
    have hnot : r ∉ univ.filter fun b : Fin n => b ≠ r ∧ pos (par b) < pos (par a) + 1 := by
      simp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hS (pos a + 1) (by omega)] at hcard
    omega
  have hG : ∀ k, k ≤ n → ∑ w ∈ univ.filter (fun w : Fin n => pos w < k),
      (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card = gC d k := by
    intro k hk
    rw [Finset.sum_congr rfl (fun w _ => hc w), gC, ← img_range pos hinj hlt hk,
      Finset.sum_image (fun x _ y _ h => hinj h)]
  have hp1 : pos (par a) + 1 ≤ n := by have := hlt (par a); omega
  have hlowG : gC d (pos (par a)) + 1 ≤ pos a := by
    have h := hN (pos (par a))
    rw [hG _ (by omega)] at h
    omega
  have huppG : pos a ≤ gC d (pos (par a) + 1) := by
    have h := hN (pos (par a) + 1)
    rw [hG _ hp1] at h
    omega
  unfold gPar
  have hset : (Finset.range n).filter (fun i => gC d (i + 1) < pos a)
      = Finset.range (pos (par a)) := by
    ext i
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hlt'⟩
      by_contra hcon
      have := gC_mono d (show pos (par a) + 1 ≤ i + 1 by omega)
      omega
    · intro hip
      refine ⟨by omega, ?_⟩
      have := gC_mono d (show i + 1 ≤ pos (par a) by omega)
      omega
  rw [hset, Finset.card_range]

/-- A minimiser of the distance spectral radius among the trees with a given degree multiset is
isomorphic to the greedy breadth-first tree (He, proof of Theorem 2). -/
theorem minimiser_iso2 {n : ℕ} (hn : 2 ≤ n) (d : ℕ → ℕ)
    (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hms : degMS T = (Multiset.range n).map d)
    (rT : ℝ) (hrT : IsDistSpectralRadius T rT)
    (hmin : ∀ T' : SimpleGraph (Fin n), T'.IsTree → degMS T' = degMS T →
      ∀ r', IsDistSpectralRadius T' r' → rT ≤ r') :
    Nonempty (T ≃g greedyTree n d) := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨rho, x, hrho, hpos, hx⟩ := tree_perron T hT hn2
  have hx0 : x ≠ 0 := fun h => by
    have h1 := hpos ⟨0, by omega⟩
    rw [h] at h1
    exact lt_irrefl _ h1
  have hrho_eq : rT = rho := specRadius_eq_of_pos T hT hn2 hrho hx hx0 hrT
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr⟩ := Finite.exists_min x
  have hparex : ∀ a : Fin n, ∃ c, a ≠ r → (T.Adj a c ∧ T.dist r a = T.dist r c + 1) := by
    intro a
    by_cases ha : a = r
    · exact ⟨r, fun h => absurd ha h⟩
    · obtain ⟨c, hc1, hc2⟩ := closer_exists hT ha
      refine ⟨c, fun _ => ⟨hc1, ?_⟩⟩
      have e1 : T.dist r a = T.dist a r := SimpleGraph.dist_comm
      have e2 : T.dist r c = T.dist c r := SimpleGraph.dist_comm
      omega
  choose par hpar using hparex
  have hcomm : ∀ a b : Fin n, T.dist a b = T.dist b a := fun a b => SimpleGraph.dist_comm
  have F1 : ∀ v z, T.Adj v z → T.dist r z = T.dist r v + 1 → x v ≤ x z :=
    fun v z hvz hd => rooted_mono hT x (fun a => (hpos a).le) hrho hx r hr hvz hd
  have F2 : ∀ u v p q, u ≠ v → T.Adj u p → T.dist r p = T.dist r u + 1 → T.Adj v q →
      T.dist r q = T.dist r v + 1 → u ∉ side T v q → v ∉ side T u p → x u ≤ x v →
      x p ≤ x q := by
    intro u v p q huv hup _ hvq _ hu hv hxuv
    by_contra hc
    have hxpq : x q < x p := not_le.mp hc
    have hT' : (swapGraph T u p v q).IsTree := swapGraph_isTree hT huv hup hvq hu hv
    obtain ⟨r', _, hr'⟩ := exists_isDistSpectralRadius (swapGraph T u p v q) hT' hn2
    have h1 : r' < rho := swap_strict hT huv hup hvq hu hv hn2 hrho hx hpos hxuv hxpq hr'
    have hms' : degMS (swapGraph T u p v q) = degMS T := by
      unfold degMS
      refine Multiset.map_congr rfl (fun a _ => ?_)
      show ((swapGraph T u p v q).neighborSet a).ncard = (T.neighborSet a).ncard
      rw [← degree_eq_ncard, ← degree_eq_ncard, swapGraph_degree hT huv hup hvq hu hv a]
    have h2 := hmin _ hT' hms' r' hr'
    rw [hrho_eq] at h2
    linarith
  obtain ⟨pos, hinj, hlt, h0, hdepth, hmono, hxm⟩ := bfs_order T hT x r par hpar F1 F2
  have hpp : ∀ a, a ≠ r → pos (par a) < pos a := by
    intro a ha
    have h2 := (hpar a ha).2
    exact hdepth _ _ (by omega)
  have hposr : ∀ b, pos b = 0 → b = r := fun b h => hinj (h.trans h0.symm)
  have hdegc := deg_children T hT r par hpar
  -- every vertex of a tree on at least two vertices has a neighbour
  have hdpos : ∀ w, 1 ≤ T.degree w := by
    intro w
    obtain ⟨b, hb⟩ : ∃ b : Fin n, w ≠ b := by
      by_cases hw : w.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by
          have h' : w.val = 1 := congrArg Fin.val h
          omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => hw (congrArg Fin.val h)⟩
    obtain ⟨c, hc, _⟩ := closer_exists hT hb
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨c, by simp [hc]⟩
  -- He's coordinated degree exchange: an earlier vertex never has smaller degree
  have F3 : ∀ u v, pos u < pos v → T.degree v ≤ T.degree u := by
    intro u v huvp
    by_contra hcon
    have hlt' : T.degree u < T.degree v := not_le.mp hcon
    have hvr : v ≠ r := fun h => by rw [h, h0] at huvp; omega
    have huv : u ≠ v := fun h => by rw [h] at huvp; omega
    have hcv : (univ.filter fun b : Fin n => b ≠ r ∧ par b = v).card + 1 = T.degree v := by
      rw [hdegc v, if_neg hvr]
    obtain ⟨Z, hZsub, hZcard⟩ := Finset.exists_subset_card_eq
      (show T.degree v - T.degree u ≤ (univ.filter fun b : Fin n => b ≠ r ∧ par b = v).card by
        have := hdpos u
        omega)
    have hZc : ∀ z ∈ Z, z ≠ r ∧ par z = v := fun z hz => by
      have h := hZsub hz
      simp only [mem_filter, mem_univ, true_and] at h
      exact h
    have hZ : ∀ z ∈ Z, T.Adj v z := fun z hz => by
      obtain ⟨hzr, hzv⟩ := hZc z hz
      have h := (hpar z hzr).1
      rw [hzv] at h
      exact h.symm
    have hZd : ∀ z ∈ Z, T.dist r z = T.dist r v + 1 := fun z hz => by
      obtain ⟨hzr, hzv⟩ := hZc z hz
      have h := (hpar z hzr).2
      rw [hzv] at h
      exact h
    have hZne : Z.Nonempty := by
      rw [← Finset.card_pos, hZcard]
      omega
    have hu : ∀ z ∈ Z, u ∉ side T v z := by
      intro z hz hin
      have hrside : r ∉ side T v z := by
        rw [mem_side]
        have h3 := hcomm z r
        have h4 := hcomm v r
        have h5 := hZd z hz
        omega
      have h5 := dist_through hT (hZ z hz) hrside hin
      have h6 := hdepth v u (by omega)
      omega
    have hxuv : x u ≤ x v := hxm u v (le_of_lt huvp)
    have hM : ∀ z ∈ Z, ∀ a ∈ side T v z, x v ≤ x a := fun z hz =>
      branch_ge hT x (fun a => (hpos a).le) hrho hx r hr (hZ z hz) (hZd z hz)
    have hT' : (mmove T v Z u).IsTree := mm_isTree hT hZ hu huv
    obtain ⟨r', _, hr'⟩ := exists_isDistSpectralRadius (mmove T v Z u) hT' hn2
    have h1 : r' < rho := mm_strict hT hn2 hrho hx hpos hZ hZne hu huv hxuv hM hr'
    -- the exchange keeps the degree multiset
    have huZ : u ∉ Z := fun h => hu u h (z_mem_side (hZ u h))
    have hnu : ∀ z ∈ Z, ¬ T.Adj u z := fun z hz h =>
      huv (cross_edge hT (hZ z hz) h.symm (z_mem_side (hZ z hz)) (hu z hz)).2
    have hcard : ((Z.card : ℕ) : ℝ) = (T.degree v : ℝ) - (T.degree u : ℝ) := by
      rw [hZcard, Nat.cast_sub (le_of_lt hlt')]
    have hdeg' : ∀ a, (mmove T v Z u).degree a = T.degree (Equiv.swap u v a) := by
      intro a
      have h := mm_degree hZ huZ hnu huv a
      rw [hcard] at h
      by_cases hau : a = u
      · rw [hau] at h ⊢
        rw [Equiv.swap_apply_left]
        rw [if_pos (rfl : u = u), if_neg huv] at h
        have h' : ((mmove T v Z u).degree u : ℝ) = (T.degree v : ℝ) := by rw [h]; ring
        exact_mod_cast h'
      · by_cases hav : a = v
        · rw [hav] at h ⊢
          rw [Equiv.swap_apply_right]
          rw [if_neg (fun h' : v = u => huv h'.symm), if_pos (rfl : v = v)] at h
          have h' : ((mmove T v Z u).degree v : ℝ) = (T.degree u : ℝ) := by rw [h]; ring
          exact_mod_cast h'
        · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
          rw [if_neg hau, if_neg hav] at h
          have h' : ((mmove T v Z u).degree a : ℝ) = (T.degree a : ℝ) := by rw [h]; ring
          exact_mod_cast h'
    have hms' : degMS (mmove T v Z u) = degMS T := by
      unfold degMS
      rw [← ms_comp (fun a => (T.neighborSet a).ncard) (Equiv.swap u v)]
      refine Multiset.map_congr rfl (fun a _ => ?_)
      show ((mmove T v Z u).neighborSet a).ncard = (T.neighborSet (Equiv.swap u v a)).ncard
      rw [← degree_eq_ncard, ← degree_eq_ncard, hdeg' a]
    have h2 := hmin _ hT' hms' r' hr'
    rw [hrho_eq] at h2
    linarith
  -- read along the listing, the degrees are the prescribed list
  have hdegd : ∀ a, T.degree a = d (pos a) := by
    have hmsT : (Finset.univ : Finset (Fin n)).val.map (fun a => T.degree a)
        = (Multiset.range n).map d := by
      rw [← hms]
      unfold degMS
      exact Multiset.map_congr rfl (fun a _ => degree_eq_ncard T a)
    exact deg_eq_of_antitone (fun a => T.degree a) d pos hinj hlt (fun a b h => F3 a b h) hd hmsT
  have hc : ∀ w, (univ.filter fun b : Fin n => b ≠ r ∧ par b = w).card
      = d (pos w) - (if pos w = 0 then 0 else 1) := by
    intro w
    have h := hdegc w
    rw [hdegd w] at h
    by_cases hw : w = r
    · rw [if_pos hw] at h
      rw [if_pos (show pos w = 0 by rw [hw]; exact h0)]
      omega
    · rw [if_neg hw] at h
      have hpw : pos w ≠ 0 := fun h' => hw (hposr w h')
      rw [if_neg hpw]
      omega
  have hform : ∀ a, a ≠ r → pos (par a) = gPar n d (pos a) :=
    parent_pos d r par pos hinj hlt h0 hpp hmono hc
  -- the listing is the isomorphism
  have hφinj : Function.Injective (fun a : Fin n => (⟨pos a, hlt a⟩ : Fin n)) := by
    intro a b hab
    exact hinj (congrArg Fin.val hab)
  have hφbij := Finite.injective_iff_bijective.mp hφinj
  refine ⟨{ toEquiv := Equiv.ofBijective _ hφbij, map_rel_iff' := ?_ }⟩
  intro a b
  show ((⟨pos a, hlt a⟩ : Fin n) ≠ ⟨pos b, hlt b⟩ ∧
      ((pos a ≠ 0 ∧ pos b = gPar n d (pos a)) ∨ (pos b ≠ 0 ∧ pos a = gPar n d (pos b))))
    ↔ T.Adj a b
  constructor
  · rintro ⟨_, ⟨ha0, hb⟩ | ⟨hb0, ha⟩⟩
    · have har : a ≠ r := fun h => ha0 (by rw [h]; exact h0)
      have hb' : b = par a := hinj (by rw [hb, hform a har])
      rw [hb']
      exact (hpar a har).1
    · have hbr : b ≠ r := fun h => hb0 (by rw [h]; exact h0)
      have ha' : a = par b := hinj (by rw [ha, hform b hbr])
      rw [ha']
      exact (hpar b hbr).1.symm
  · intro hab
    refine ⟨fun h => hab.ne (hinj (congrArg Fin.val h)), ?_⟩
    have h3 := hcomm r a
    have h4 := hcomm r b
    rcases adj_dist hT hab r with h | h
    · have har : a ≠ r := by
        intro h'
        rw [h', SimpleGraph.dist_self] at h
        omega
      obtain ⟨h1, h2⟩ := hpar a har
      have h5 := hcomm r (par a)
      have e1 : T.dist b r + 1 = T.dist a r := by omega
      have e2 : T.dist (par a) r + 1 = T.dist a r := by omega
      have hb' : b = par a := closer_unique hT hab h1 e1 e2
      left
      exact ⟨fun h0' => har (hposr a h0'), by rw [hb']; exact hform a har⟩
    · have hbr : b ≠ r := by
        intro h'
        rw [h', SimpleGraph.dist_self] at h
        omega
      obtain ⟨h1, h2⟩ := hpar b hbr
      have h5 := hcomm r (par b)
      have e1 : T.dist a r + 1 = T.dist b r := by omega
      have e2 : T.dist (par b) r + 1 = T.dist b r := by omega
      have ha' : a = par b := closer_unique hT hab.symm h1 e1 e2
      right
      exact ⟨fun h0' => hbr (hposr b h0'), by rw [ha']; exact hform b hbr⟩

/-- The trees on `Fin n` with degree multiset `D`. -/
abbrev MSClass (n : ℕ) (D : Multiset ℕ) : Type :=
  {T : SimpleGraph (Fin n) // T.IsTree ∧ degMS T = D}

/-- **Theorem 2 of Zixuan He, "Greedy breadth-first trees minimise distance spectral radii"**
(Zenodo, doi:10.5281/zenodo.24871086), answering M. Goubko's Conjecture 1
(arXiv:1507.01733v2).  Let `n ≥ 2` and let `d 0 ≥ d 1 ≥ ⋯ ≥ d (n-1)` list a degree multiset
that some tree on `n` vertices realises.  Then the greedy breadth-first tree `greedyTree n d` is a
tree with that degree multiset; among all trees on `n` vertices with that degree multiset it
minimises the distance spectral radius (the largest eigenvalue of the distance matrix); and every
tree of the class with the same distance spectral radius is isomorphic to it. -/
theorem he_theorem2 (n : ℕ) (hn : 2 ≤ n) (d : ℕ → ℕ) (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (hreal : ∃ T₀ : SimpleGraph (Fin n), T₀.IsTree ∧ degMS T₀ = (Multiset.range n).map d) :
    (greedyTree n d).IsTree ∧ degMS (greedyTree n d) = (Multiset.range n).map d ∧
    ∀ T : SimpleGraph (Fin n), T.IsTree → degMS T = (Multiset.range n).map d →
      ∀ r r₀ : ℝ, IsDistSpectralRadius T r → IsDistSpectralRadius (greedyTree n d) r₀ →
        r₀ ≤ r ∧ (r = r₀ → Nonempty (T ≃g greedyTree n d)) := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨T₀, hT₀, hms₀⟩ := hreal
  have hCne : Nonempty (MSClass n ((Multiset.range n).map d)) := ⟨⟨T₀, hT₀, hms₀⟩⟩
  have hex : ∀ T : MSClass n ((Multiset.range n).map d), ∃ r : ℝ, IsDistSpectralRadius T.1 r :=
    fun T => by
      obtain ⟨r, _, hr⟩ := exists_isDistSpectralRadius T.1 T.2.1 hn2
      exact ⟨r, hr⟩
  choose f hf using hex
  obtain ⟨Tm, hTm⟩ := Finite.exists_min f
  have key : ∀ T : MSClass n ((Multiset.range n).map d), (∀ T', f T ≤ f T') →
      Nonempty (T.1 ≃g greedyTree n d) := by
    intro T hTmin
    refine minimiser_iso2 hn d hd T.1 T.2.1 T.2.2 (f T) (hf T) ?_
    intro T' hT' hms' r' hr'
    have hms'' : degMS T' = (Multiset.range n).map d := by rw [hms', T.2.2]
    have h1 := hTmin ⟨T', hT', hms''⟩
    have h2 : r' = f ⟨T', hT', hms''⟩ := hr'.unique (hf ⟨T', hT', hms''⟩)
    rw [h2]; exact h1
  obtain ⟨φ⟩ := key Tm hTm
  have hG : (greedyTree n d).IsTree := Referee.iso_isTree φ Tm.2.1
  have hGms : degMS (greedyTree n d) = (Multiset.range n).map d := by
    rw [degMS_iso φ, Tm.2.2]
  have hr0 : IsDistSpectralRadius (greedyTree n d) (f Tm) :=
    iso_specRadius Tm.2.1.connected hG.connected φ (hf Tm)
  refine ⟨hG, hGms, ?_⟩
  intro T hT hms r r₀ hr hr₀
  have e0 : r₀ = f Tm := hr₀.unique hr0
  have e1 : r = f ⟨T, hT, hms⟩ := hr.unique (hf ⟨T, hT, hms⟩)
  refine ⟨by rw [e0, e1]; exact hTm _, fun heq => ?_⟩
  exact key ⟨T, hT, hms⟩ (fun T' => by rw [← e1, heq, e0]; exact hTm T')

/-- Theorem 2 in terms of the number `ρ(D(T)) = specRadius T`. -/
theorem he_theorem2' (n : ℕ) (hn : 2 ≤ n) (d : ℕ → ℕ) (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hms : degMS T = (Multiset.range n).map d) :
    specRadius (greedyTree n d) ≤ specRadius T ∧
      (specRadius T = specRadius (greedyTree n d) → Nonempty (T ≃g greedyTree n d)) := by
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨hG, _, h⟩ := he_theorem2 n hn d hd ⟨T, hT, hms⟩
  exact h T hT hms _ _ (specRadius_spec T hT hn2) (specRadius_spec _ hG hn2)

end GreedyTree

end HeTree

