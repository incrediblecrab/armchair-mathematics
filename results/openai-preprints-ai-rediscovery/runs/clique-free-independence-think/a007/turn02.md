```lean
/-- The two intercepts of the line of direction `(1,i,i²)` through `p`. -/
def parabolaFiber {K : Type*} [Field K] (i : K) (p : K × K × K) : K × K :=
  (p.2.1 - i * p.1, p.2.2 - i^2 * p.1)

/-- A deterministic overlay requiring no vertex deletions. Over `ZMod p` for prime
`p`, each direction partitions `p³` vertices into `p²` lines of size `p`.
One may install an arbitrary, separately chosen `K_r`-free graph on each line:
their union is still `K_r`-free, regardless of the number of directions used. -/
theorem parabola_overlay_cliqueFree
    {K : Type*} [Field K] {r : ℕ} (hr : 2 ≤ r)
    (H : K → K × K → SimpleGraph K)
    (hH : ∀ i b, (H i b).CliqueFree r)
    (G : SimpleGraph (K × K × K))
    (hG : ∀ {u v}, G.Adj u v → ∃ i : K,
      parabolaFiber i u = parabolaFiber i v ∧
        (H i (parabolaFiber i u)).Adj u.1 v.1) :
    G.CliqueFree r := by
  classical
  intro t ht
  obtain ⟨hc, hcard⟩ := ht
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
    (show 1 < t.card by omega)
  obtain ⟨i, hi, ei⟩ := hG (hc hp hq hpq)
  have hline (z : K × K × K) (hz : z ∈ t) :
      parabolaFiber i p = parabolaFiber i z := by
    by_cases hpz : p = z
    · subst z
      rfl
    by_cases hqz : q = z
    · subst z
      exact hi
    obtain ⟨j, hj, _⟩ := hG (hc hp hz hpz)
    obtain ⟨k, hk, _⟩ := hG (hc hq hz hqz)
    have a₁ := congrArg Prod.fst hi
    have a₂ := congrArg Prod.snd hi
    have b₁ := congrArg Prod.fst hj
    have b₂ := congrArg Prod.snd hj
    have c₁ := congrArg Prod.fst hk
    have c₂ := congrArg Prod.snd hk
    dsimp only [parabolaFiber] at a₁ a₂ b₁ b₂ c₁ c₂
    have hdet : (i - j) * (i - k) * (p.1 - q.1) = 0 := by
      linear_combination (j + k) * (a₁ - b₁ + c₁) - (a₂ - b₂ + c₂)
    have hprod := (mul_eq_zero.mp hdet).resolve_right (sub_ne_zero.mpr ei.ne)
    rcases mul_eq_zero.mp hprod with hij | hik
    · simpa only [sub_eq_zero.mp hij] using hj
    · exact hi.trans (by simpa only [sub_eq_zero.mp hik] using hk)
  have hedge (u : K × K × K) (hu : u ∈ t) (v : K × K × K) (hv : v ∈ t)
      (hne : u ≠ v) : (H i (parabolaFiber i p)).Adj u.1 v.1 := by
    obtain ⟨j, hj, ej⟩ := hG (hc hu hv hne)
    have a := congrArg Prod.fst ((hline u hu).symm.trans (hline v hv))
    have b := congrArg Prod.fst hj
    dsimp only [parabolaFiber] at a b
    have he : (i - j) * (u.1 - v.1) = 0 := by linear_combination b - a
    have hij := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr ej.ne))
    subst j
    rw [hline u hu]
    exact ej
  have hinj : Set.InjOn (fun u : K × K × K => u.1) (↑t : Set (K × K × K)) := by
    intro u hu v hv huv
    by_contra hne
    exact (hedge u hu v hv hne).ne huv
  apply hH i (parabolaFiber i p) (t.image Prod.fst)
  constructor
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hedge u hu v hv (fun h => hab (congrArg Prod.fst h))
  · rw [Finset.card_image_of_injOn hinj, hcard]
```
