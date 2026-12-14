import HeTree.TermMove

/-! # He's Theorem 3: the greedy breadth-first tree minimises the terminal distance spectral radius for a prescribed degree multiset (Goubko's Conjecture 2) -/

open Finset Matrix

set_option linter.unusedSectionVars false
set_option linter.deprecated false

/-! ## He's Theorem 3 (Goubko's Conjecture 2): assembly — new -/

namespace HeTree

open Finset Matrix

section Theorem3

/-- The closing step of the proof of Theorem 2, as a lemma (its body is the last part of
`minimiser_iso2` in HeTree/Theorem2.lean, unchanged): a rooted breadth-first listing along which
the degrees are weakly nonincreasing identifies the tree with the greedy breadth-first tree. -/
theorem iso_of_sorted {n : ℕ} (d : ℕ → ℕ) (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (hT : T.IsTree)
    (hms : degMS T = (Multiset.range n).map d) (r : Fin n) (par : Fin n → Fin n)
    (hpar : ∀ a, a ≠ r → T.Adj a (par a) ∧ T.dist r a = T.dist r (par a) + 1)
    (pos : Fin n → ℕ) (hinj : Function.Injective pos) (hlt : ∀ a, pos a < n) (h0 : pos r = 0)
    (hdepth : ∀ a b, T.dist r a < T.dist r b → pos a < pos b)
    (hmono : ∀ a b, a ≠ r → b ≠ r → pos a < pos b → pos (par a) ≤ pos (par b))
    (F3 : ∀ u v, pos u < pos v → T.degree v ≤ T.degree u) :
    Nonempty (T ≃g greedyTree n d) := by
  have hpp : ∀ a, a ≠ r → pos (par a) < pos a := by
    intro a ha
    have h2 := (hpar a ha).2
    exact hdepth _ _ (by omega)
  have hposr : ∀ b, pos b = 0 → b = r := fun b h => hinj (h.trans h0.symm)
  have hdegc := deg_children T hT r par hpar
  have hcomm : ∀ a b : Fin n, T.dist a b = T.dist b a := fun a b => SimpleGraph.dist_comm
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

/-- All trees with the same degree multiset have the same number of leaves. -/
theorem leaves_card_eq {n : ℕ} {T T' : SimpleGraph (Fin n)} (h : degMS T = degMS T') :
    (leaves T).card = (leaves T').card := by
  have h1 := congrArg (Multiset.countP (fun m => m = 1)) h
  unfold degMS at h1
  rw [Multiset.countP_map, Multiset.countP_map] at h1
  exact h1

/-- A terminal minimiser with at least three leaves is isomorphic to the greedy breadth-first
tree (He, proof of Theorem 3, with the degree exchange `term_F3`). -/
theorem minimiser_iso3 {n : ℕ} (hn : 2 ≤ n) (d : ℕ → ℕ)
    (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hms : degMS T = (Multiset.range n).map d)
    (h3 : 3 ≤ (leaves T).card) (rT : ℝ) (hrT : IsTermSpectralRadius T rT)
    (hmin : ∀ T' : SimpleGraph (Fin n), T'.IsTree → degMS T' = degMS T →
      ∀ r', IsTermSpectralRadius T' r' → rT ≤ r') :
    Nonempty (T ≃g greedyTree n d) := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨rho, x, hrho, hpos, hx0, hx⟩ := term_perron T hT hn2
  have hrho_eq : rT = rho := hrT.unique (isTerm_of_pair T hT hn2 hrho hx hx0)
  have hmin' : ∀ T' : SimpleGraph (Fin n), T'.IsTree → degMS T' = degMS T →
      ∀ r', IsTermSpectralRadius T' r' → rho ≤ r' := by
    intro T' hT' hms' r' hr'
    rw [← hrho_eq]
    exact hmin T' hT' hms' r' hr'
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
  have F1 : ∀ v z, T.Adj v z → T.dist r z = T.dist r v + 1 → x v ≤ x z := fun v z hvz hd =>
    rooted_mono_t hT x (lw T x) (lw_nonneg_of hpos) hrho hx r hr hvz hd
  have F2 := term_F2 T hT hn hrho hpos hx0 hx hmin' r
  obtain ⟨pos, hinj, hlt, h0, hdepth, hmono, hxm⟩ := bfs_order T hT x r par hpar F1 F2
  have F3' := term_F3 T hT hn hrho hpos hx0 hx hmin' h3 r hr pos hinj h0 hdepth hxm
  have F3 : ∀ u v, pos u < pos v → T.degree v ≤ T.degree u := fun u v h => by
    rw [degree_eq_ncard, degree_eq_ncard]
    exact F3' u v h
  exact iso_of_sorted d hd T hT hms r par hpar pos hinj hlt h0 hdepth hmono F3

/-- **Theorem 3 of Zixuan He, "Greedy breadth-first trees minimise distance spectral radii"**
(Zenodo, doi:10.5281/zenodo.24871086), answering M. Goubko's Conjecture 2 (arXiv:1507.01733v2):
"For every realisable degree multiset of a tree on `n ≥ 2` vertices, the greedy breadth-first
tree attains the minimum of `ρ(C)` among trees with that multiset, where `C` is indexed by the
leaves of each tree and uses distances in the whole tree."  Let `d 0 ≥ ⋯ ≥ d (n-1)` list a
degree multiset that some tree on `n ≥ 2` vertices realises.  Then `greedyTree n d` is a tree
with that multiset, it has a terminal distance spectral radius (the largest eigenvalue of its
leaf-to-leaf distance matrix), and that radius is at most the terminal radius of every tree with
the multiset.  That `greedyTree n d` is a tree with the multiset is the merged `he_theorem2`. -/
theorem he_theorem3 (n : ℕ) (hn : 2 ≤ n) (d : ℕ → ℕ) (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (hreal : ∃ T₀ : SimpleGraph (Fin n), T₀.IsTree ∧ degMS T₀ = (Multiset.range n).map d) :
    (greedyTree n d).IsTree ∧ degMS (greedyTree n d) = (Multiset.range n).map d ∧
    (∃ r₀ : ℝ, IsTermSpectralRadius (greedyTree n d) r₀) ∧
    ∀ T : SimpleGraph (Fin n), T.IsTree → degMS T = (Multiset.range n).map d →
      ∀ r r₀ : ℝ, IsTermSpectralRadius T r → IsTermSpectralRadius (greedyTree n d) r₀ →
        r₀ ≤ r := by
  classical
  have hn2 : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  obtain ⟨hG, hGms, -⟩ := he_theorem2 n hn d hd hreal
  obtain ⟨rho₀, x₀, hrho₀, _, hx₀0, hx₀⟩ := term_perron (greedyTree n d) hG hn2
  have hG0 : IsTermSpectralRadius (greedyTree n d) rho₀ := isTerm_of_pair _ hG hn2 hrho₀ hx₀ hx₀0
  refine ⟨hG, hGms, ⟨rho₀, hG0⟩, ?_⟩
  intro T hT hms r r₀ hr hr₀
  have hcardT : (leaves T).card = (leaves (greedyTree n d)).card :=
    leaves_card_eq (by rw [hms, hGms])
  have h2G := two_le_leaves _ hG hn2
  rcases Nat.lt_or_ge (leaves (greedyTree n d)).card 3 with hlt | hge
  · -- two leaves: every tree of the class has terminal radius `n - 1`
    have hc2 : (leaves (greedyTree n d)).card = 2 := by omega
    have e1 := hr.unique (two_leaves_term T hT hn2 (by rw [hcardT]; exact hc2))
    have e2 := hr₀.unique (two_leaves_term _ hG hn2 hc2)
    rw [e1, e2]
  · -- at least three leaves: a terminal minimiser is isomorphic to the greedy tree
    obtain ⟨T₀, hT₀, hms₀⟩ := hreal
    have hex : ∀ T : MSClass n ((Multiset.range n).map d), ∃ r : ℝ, IsTermSpectralRadius T.1 r :=
      fun T => by
        obtain ⟨ρ, y, hρ, _, hy0, hy⟩ := term_perron T.1 T.2.1 hn2
        exact ⟨ρ, isTerm_of_pair _ T.2.1 hn2 hρ hy hy0⟩
    choose f hf using hex
    have hCne : Nonempty (MSClass n ((Multiset.range n).map d)) := ⟨⟨T₀, hT₀, hms₀⟩⟩
    obtain ⟨Tm, hTm⟩ := Finite.exists_min f
    have hTm3 : 3 ≤ (leaves Tm.1).card := by
      rw [leaves_card_eq (show degMS Tm.1 = degMS (greedyTree n d) by rw [Tm.2.2, hGms])]
      exact hge
    have hminTm : ∀ T' : SimpleGraph (Fin n), T'.IsTree → degMS T' = degMS Tm.1 →
        ∀ r', IsTermSpectralRadius T' r' → f Tm ≤ r' := by
      intro T' hT' hms' r' hr'
      have hms'' : degMS T' = (Multiset.range n).map d := by rw [hms', Tm.2.2]
      have h1 := hTm ⟨T', hT', hms''⟩
      have h2 : r' = f ⟨T', hT', hms''⟩ := hr'.unique (hf ⟨T', hT', hms''⟩)
      rw [h2]
      exact h1
    obtain ⟨φ⟩ := minimiser_iso3 hn d hd Tm.1 Tm.2.1 Tm.2.2 hTm3 (f Tm) (hf Tm) hminTm
    have hr0 : IsTermSpectralRadius (greedyTree n d) (f Tm) :=
      iso_isTermSpectralRadius Tm.2.1 hG hn2 φ (hf Tm)
    have e0 : r₀ = f Tm := hr₀.unique hr0
    have e1 : r = f ⟨T, hT, hms⟩ := hr.unique (hf ⟨T, hT, hms⟩)
    rw [e0, e1]
    exact hTm _

/-- **Beyond He's statement** (He proves attainment only and does not claim uniqueness): when
the multiset has at least three ones, every tree of the class attaining the minimum terminal
radius is isomorphic to the greedy breadth-first tree. -/
theorem he_theorem3_unique (n : ℕ) (hn : 2 ≤ n) (d : ℕ → ℕ)
    (hd : ∀ i j, i ≤ j → j < n → d j ≤ d i)
    (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hms : degMS T = (Multiset.range n).map d)
    (h3 : 3 ≤ (leaves T).card) (r r₀ : ℝ) (hr : IsTermSpectralRadius T r)
    (hr₀ : IsTermSpectralRadius (greedyTree n d) r₀) (heq : r = r₀) :
    Nonempty (T ≃g greedyTree n d) := by
  obtain ⟨_, _, _, hmin⟩ := he_theorem3 n hn d hd ⟨T, hT, hms⟩
  refine minimiser_iso3 hn d hd T hT hms h3 r hr ?_
  intro T' hT' hms' r' hr'
  have hms'' : degMS T' = (Multiset.range n).map d := by rw [hms', hms]
  rw [heq]
  exact hmin T' hT' hms'' r' r₀ hr' hr₀

end Theorem3

end HeTree
