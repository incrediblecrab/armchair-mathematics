```lean
theorem netGraph_ancestor {V X : Type*} [PseudoMetricSpace X]
    (layer : ℕ → Set V) (foot : V → X) (cost : V → V → ℝ)
    (h : ℕ → ℝ) (L : ℕ) (hd : ∀ k, h (k+1) = 2*h k)
    (hself : ∀ u, cost u u = 0)
    (htri : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (parent : ∀ k < L, ∀ u ∈ layer k, ∃ v ∈ layer (k+1),
      dist (foot u) (foot v) ≤ 2*h k ∧ cost u v ≤ 6*h k)
    (i : ℕ) (u : V) (hu : u ∈ layer i) :
    ∀ j, i ≤ j → j ≤ L → ∃ w ∈ layer j,
      dist (foot u) (foot w) ≤ 2*(h j-h i) ∧ cost u w ≤ 6*(h j-h i) := by
  intro j
  induction j with
  | zero =>
    intro hij _
    have hi : i = 0 := by omega
    subst i
    exact ⟨u, hu, by simp, by simp [hself]⟩
  | succ j ih =>
    intro hij hjL
    by_cases he : i = j+1
    · subst i
      exact ⟨u, hu, by simp, by simp [hself]⟩
    obtain ⟨v, hv, hf, hc⟩ := ih (by omega) (by omega)
    obtain ⟨w, hw, hf', hc'⟩ := parent j (by omega) v hv
    refine ⟨w, hw, ?_, ?_⟩
    · linarith only [hf, hf', hd j, dist_triangle (foot u) (foot v) (foot w)]
    · linarith only [hc, hc', hd j, htri u v w]

theorem netGraph_route_scale (h : ℕ → ℝ) (start L : ℕ) (d δ : ℝ)
    (hd : ∀ k, h (k+1) = 2*h k) (hst : start ≤ L)
    (hsmall : h start ≤ 2*δ) (htop : d ≤ 4*h L) (hdδ : d ≤ δ)
    (hδ : 0 ≤ δ) :
    ∃ j, start ≤ j ∧ j ≤ L ∧ d ≤ 4*h j ∧ h j ≤ 2*δ := by
  classical
  have H : ∃ j, start ≤ j ∧ d ≤ 4*h j := ⟨L, hst, htop⟩
  let j := Nat.find H
  have hs : start ≤ j ∧ d ≤ 4*h j := Nat.find_spec H
  refine ⟨j, hs.1, Nat.find_min' H ⟨hst, htop⟩, hs.2, ?_⟩
  by_cases he : j = start
  · simpa only [he] using hsmall
  have hp : j-1 < j := by omega
  have hn := Nat.find_min H (show j-1 < Nat.find H from hp)
  have hlo : start ≤ j-1 := by omega
  have hprev : 4*h (j-1) < d := lt_of_not_ge (fun hu => hn ⟨hlo, hu⟩)
  have hg := hd (j-1)
  rw [show j-1+1 = j by omega] at hg
  linarith only [hg, hprev, hdδ, hδ]

theorem netGraph_vertex_route {V X : Type*} [PseudoMetricSpace X]
    (layer : ℕ → Set V) (foot : V → X) (cost : V → V → ℝ)
    (h : ℕ → ℝ) (L : ℕ) (hd : ∀ k, h (k+1) = 2*h k)
    (hp : ∀ k, 0 ≤ h k) (hself : ∀ u, cost u u = 0)
    (hsymm : ∀ u v, cost u v = cost v u)
    (htri : ∀ u v w, cost u w ≤ cost u v + cost v w)
    (parent : ∀ k < L, ∀ u ∈ layer k, ∃ v ∈ layer (k+1),
      dist (foot u) (foot v) ≤ 2*h k ∧ cost u v ≤ 6*h k)
    (lateral : ∀ k ≤ L, ∀ u ∈ layer k, ∀ v ∈ layer k,
      dist (foot u) (foot v) ≤ 8*h k → cost u v ≤ 12*h k)
    (m n : ℕ) (u v : V) (hu : u ∈ layer m) (hv : v ∈ layer n)
    (hm : m ≤ L) (hn : n ≤ L) (δ : ℝ)
    (hsmall : h (max m n) ≤ 2*δ) (htop : dist (foot u) (foot v) ≤ 4*h L)
    (hdδ : dist (foot u) (foot v) ≤ δ) :
    cost u v ≤ 48*δ := by
  obtain ⟨j, hst, hjL, hdj, hjδ⟩ := netGraph_route_scale h (max m n) L
    (dist (foot u) (foot v)) δ hd (max_le hm hn) hsmall htop hdδ
    (dist_nonneg.trans hdδ)
  obtain ⟨w, hw, hwu, hcwu⟩ := netGraph_ancestor layer foot cost h L hd hself htri
    parent m u hu j ((le_max_left m n).trans hst) hjL
  obtain ⟨z, hz, hzv, hczv⟩ := netGraph_ancestor layer foot cost h L hd hself htri
    parent n v hv j ((le_max_right m n).trans hst) hjL
  have hwz : dist (foot w) (foot z) ≤ 8*h j := by
    rw [dist_comm (foot u) (foot w)] at hwu
    linarith only [dist_triangle (foot w) (foot u) (foot z),
      dist_triangle (foot u) (foot v) (foot z), hwu, hzv, hdj, hp m, hp n]
  have hmid := lateral j hjL w hw z hz hwz
  rw [hsymm v z] at hczv
  linarith only [htri u w v, htri w z v, hcwu, hczv, hmid, hjδ, hp m, hp n]
```
