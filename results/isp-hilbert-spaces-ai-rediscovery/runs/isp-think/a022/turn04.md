```lean
theorem invariant_of_singular_two_power_compressions
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (x y : H) (f g : H →L[ℂ] ℂ)
    (hx : x ≠ 0) (hy : ∀ s : ℂ, y ≠ s • x)
    (hf : f ≠ 0) (hg : ∀ s : ℂ, g ≠ s • f)
    (hs : ∀ i j : ℕ,
      let L := fun z : H => ((T : H → H)^[i]) z + ((T : H → H)^[j]) z
      f (L x) * g (L y) = f (L y) * g (L x)) :
    ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
      ∀ z ∈ M, T z ∈ M := by
  let w (n : ℕ) (z : H) := ((T : H → H)^[n]) z
  have cert (v : H) (hv : v ≠ 0) (l : H →L[ℂ] ℂ) (hl : l ≠ 0)
      (hm : ∀ n : ℕ, l (w n v) = 0) :
      ∃ M : Submodule ℂ H, IsClosed (M : Set H) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧
        ∀ z ∈ M, T z ∈ M := by
    apply (exists_invariant_iff_exists_noncyclic T).mpr
    refine ⟨v, hv, fun he => hl ?_⟩
    have hle := orbitClosure_le_of_iterates_mem T v
      (LinearMap.ker l.toLinearMap) l.isClosed_ker hm
    rw [he] at hle
    apply ContinuousLinearMap.ext
    intro z
    exact hle (show z ∈ (⊤ : Submodule ℂ H) from trivial)
  have comb {E : Type} [AddCommGroup E] [Module ℂ E] (v z : E)
      (hz : ∀ s : ℂ, z ≠ s • v) {p q : ℂ} (hp : p ≠ 0) :
      p • z - q • v ≠ 0 := by
    intro he
    have hh := congrArg (fun e : E => p⁻¹ • e) (sub_eq_zero.mp he)
    exact hz (p⁻¹ * q) (by
      simpa only [smul_smul, inv_mul_cancel₀ hp, one_smul] using hh)
  let a (n : ℕ) := f (w n x)
  let b (n : ℕ) := f (w n y)
  let c (n : ℕ) := g (w n x)
  let d (n : ℕ) := g (w n y)
  have hpair (i j : ℕ) :
      (a i + a j) * (d i + d j) = (b i + b j) * (c i + c j) := by
    simpa only [a, b, c, d, w, map_add] using hs i j
  have hdiag (n : ℕ) : a n * d n = b n * c n := by
    linear_combination (1 / 4 : ℂ) * (hpair n n)
  by_cases hp : ∃ i, a i ≠ 0
  · obtain ⟨i, hi⟩ := hp
    apply cert (a i • y - b i • x) (comb x y hy hi)
      (a i • g - c i • f) (comb f g hg hi)
    intro n
    have step (k : ℕ) (z : H) : w (k + 1) z = T (w k z) :=
      Function.iterate_succ_apply' (T : H → H) k z
    have hlin (s t : ℂ) (k : ℕ) :
        w k (s • y - t • x) = s • w k y - t • w k x := by
      induction k with
      | zero => rfl
      | succ k ih => simp only [step, ih, map_sub, map_smul]
    change a i * g (w n (a i • y - b i • x)) -
      c i * f (w n (a i • y - b i • x)) = 0
    simp only [hlin, map_sub, map_smul, smul_eq_mul]
    change a i * (a i * d n - b i * c n) -
      c i * (a i * b n - b i * a n) = 0
    linear_combination a i * (hpair i n) -
      (a i + a n) * (hdiag i) - a i * (hdiag n)
  · apply cert x hx f hf
    intro n
    by_contra hn
    exact hp ⟨n, hn⟩
```
