```lean
open scoped BigOperators

/-- Among any good half of the port permutations, some overlay can be made
monochromatic on every clique by deleting at most `4 * u * v` vertices.
For disjoint copies of two gadgets, `u` and `v` depend only on the gadget
sizes, not on the number of copies. The repair is an induced restriction,
so it does not introduce any new independent sets. -/
theorem clique_safe_port_overlay
    {V A B : Type*} [Fintype V] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (a : V → A) (b : V → B) (u v : ℕ) (hn : 2 ≤ Fintype.card V)
    (ha : ∀ x, ((Finset.univ.erase x).filter (fun y => a y = a x)).card ≤ u)
    (hb : ∀ x, ((Finset.univ.erase x).filter (fun y => b y = b x)).card ≤ v)
    (good : Finset (Equiv.Perm V))
    (hgood : Fintype.card (Equiv.Perm V) ≤ 2 * good.card) :
    ∃ σ ∈ good, ∃ W : Finset V, Fintype.card V - W.card ≤ 4 * u * v ∧
      ∀ (G H : SimpleGraph V),
        (∀ ⦃x y⦄, G.Adj x y → a x = a y) →
        (∀ ⦃x y⦄, H.Adj x y → b (σ x) = b (σ y)) →
        ∀ s : Set V, s ⊆ (W : Set V) → (G ⊔ H).IsClique s →
          G.IsClique s ∨ H.IsClique s := by
  classical
  let n := Fintype.card V
  let N := Fintype.card (Equiv.Perm V)
  let hit (σ : Equiv.Perm V) (x y : V) : ℕ :=
    if b (σ y) = b (σ x) then 1 else 0
  let T (x y : V) := ∑ σ : Equiv.Perm V, hit σ x y
  have same (x y z : V) (hy : y ≠ x) (hz : z ≠ x) : T x y = T x z := by
    let e : Equiv.Perm V := Equiv.swap y z
    let p : Equiv.Perm (Equiv.Perm V) :=
      { toFun := fun σ => e.trans σ
        invFun := fun σ => e.symm.trans σ
        left_inv := by
          intro σ
          apply Equiv.ext
          intro i
          change σ (e (e.symm i)) = σ i
          rw [e.apply_symm_apply]
        right_inv := by
          intro σ
          apply Equiv.ext
          intro i
          change σ (e.symm (e i)) = σ i
          rw [e.symm_apply_apply] }
    have ex : e x = x := Equiv.swap_apply_of_ne_of_ne hy.symm hz.symm
    have ey : e y = z := Equiv.swap_apply_left y z
    calc
      T x y = ∑ σ : Equiv.Perm V, hit (p σ) x y :=
        (p.sum_comp (fun σ : Equiv.Perm V => hit σ x y)).symm
      _ = T x z := by
        unfold T
        apply Finset.sum_congr rfl
        intro σ _
        change (if b (σ (e y)) = b (σ (e x)) then (1 : ℕ) else 0) =
          (if b (σ z) = b (σ x) then 1 else 0)
        rw [ex, ey]
  have point (σ : Equiv.Perm V) (x : V) :
      (∑ z ∈ Finset.univ.erase x, hit σ x z) ≤ v := by
    let E := (Finset.univ.erase x).filter (fun z => b (σ z) = b (σ x))
    have hmap : E.image σ ⊆
        (Finset.univ.erase (σ x)).filter (fun w => b w = b (σ x)) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨hz₀, hz₁⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hz₀).1 (σ.injective h), Finset.mem_univ _⟩, hz₁⟩
    calc
      (∑ z ∈ Finset.univ.erase x, hit σ x z) = ∑ _z ∈ E, (1 : ℕ) := by
        simp only [E, hit, Finset.sum_filter]
      _ = E.card := by simp
      _ = (E.image σ).card := (Finset.card_image_of_injective E σ.injective).symm
      _ ≤ v := (Finset.card_le_card hmap).trans (hb (σ x))
  have pairBound (x y : V) (hy : y ≠ x) : (n - 1) * T x y ≤ N * v := by
    calc
      (n - 1) * T x y = ∑ _z ∈ Finset.univ.erase x, T x y := by
        simp [n, Finset.card_erase_of_mem (Finset.mem_univ x), nsmul_eq_mul]
      _ = ∑ z ∈ Finset.univ.erase x, T x z :=
        Finset.sum_congr rfl fun z hz => same x y z hy (Finset.mem_erase.mp hz).1
      _ = ∑ σ : Equiv.Perm V, ∑ z ∈ Finset.univ.erase x, hit σ x z := by
        unfold T
        rw [Finset.sum_comm]
      _ ≤ ∑ _σ : Equiv.Perm V, v := Finset.sum_le_sum fun σ _ => point σ x
      _ = N * v := by simp [N, nsmul_eq_mul]
  let R (x : V) := (Finset.univ.erase x).filter (fun y => a y = a x)
  let C (σ : Equiv.Perm V) (x : V) := ∑ y ∈ R x, hit σ x y
  let cost (σ : Equiv.Perm V) := ∑ x : V, C σ x
  have row (x : V) : (n - 1) * (∑ σ : Equiv.Perm V, C σ x) ≤ u * (N * v) := by
    calc
      (n - 1) * (∑ σ : Equiv.Perm V, C σ x) = ∑ y ∈ R x, (n - 1) * T x y := by
        dsimp only [C, T]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _y ∈ R x, N * v := Finset.sum_le_sum fun y hy =>
        pairBound x y (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).1
      _ ≤ u * (N * v) := by
        simpa [R, nsmul_eq_mul] using Nat.mul_le_mul_right (N * v) (ha x)
  have total : (n - 1) * (∑ σ : Equiv.Perm V, cost σ) ≤ n * (u * (N * v)) := by
    calc
      (n - 1) * (∑ σ : Equiv.Perm V, cost σ) =
          ∑ x : V, (n - 1) * (∑ σ : Equiv.Perm V, C σ x) := by
        dsimp only [cost]
        rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _x : V, u * (N * v) := Finset.sum_le_sum fun x _ => row x
      _ = n * (u * (N * v)) := by simp [n, nsmul_eq_mul]
  obtain ⟨σ, hσ, hc⟩ : ∃ σ ∈ good, cost σ ≤ 4 * u * v := by
    have hn₂ : 2 ≤ n := hn
    have hn' : n ≤ 2 * (n - 1) := by omega
    have sub : (∑ σ ∈ good, cost σ) ≤ ∑ σ : Equiv.Perm V, cost σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
        (fun _ _ _ => Nat.zero_le _)
    have lim : (n - 1) * (∑ σ ∈ good, cost σ) ≤
        (n - 1) * (good.card * (4 * u * v)) := calc
      _ ≤ (n - 1) * (∑ σ : Equiv.Perm V, cost σ) := Nat.mul_le_mul_left _ sub
      _ ≤ n * (u * (N * v)) := total
      _ ≤ (2 * (n - 1)) * (u * ((2 * good.card) * v)) :=
        Nat.mul_le_mul hn' (Nat.mul_le_mul_left u (Nat.mul_le_mul_right v hgood))
      _ = _ := by ring
    have avg : (∑ σ ∈ good, cost σ) ≤ good.card * (4 * u * v) := by
      by_contra! h
      exact (not_lt_of_ge lim) (Nat.mul_lt_mul_of_pos_left h (by omega))
    have hp : 0 < Fintype.card (Equiv.Perm V) := Fintype.card_pos
    have hg : 0 < good.card := by omega
    by_contra! hbad
    have low : good.card * (4 * u * v + 1) ≤ ∑ σ ∈ good, cost σ := calc
      _ = ∑ _σ ∈ good, (4 * u * v + 1) := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => hbad τ hτ
    rw [Nat.mul_succ] at low
    omega
  let W := (Finset.univ : Finset V).filter (fun x => C σ x = 0)
  let D := (Finset.univ : Finset V) \ W
  have size : n - W.card ≤ cost σ := calc
    n - W.card = D.card := by
      symm
      simpa [D, n] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    _ = ∑ _x ∈ D, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ D, C σ x := by
      apply Finset.sum_le_sum
      intro x hx
      have h : C σ x ≠ 0 := fun he =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      omega
    _ ≤ cost σ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun _ _ _ => Nat.zero_le _)
  have inj : Set.InjOn (fun x => (a x, b (σ x))) (W : Set V) := by
    intro x hx y _ hxy
    by_contra hne
    have hy : y ∈ R x := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, (congrArg Prod.fst hxy).symm⟩
    have he : b (σ y) = b (σ x) := (congrArg Prod.snd hxy).symm
    have hle : hit σ x y ≤ C σ x :=
      Finset.single_le_sum (f := fun z => hit σ x z) (fun _ _ => Nat.zero_le _) hy
    have hz : C σ x = 0 := (Finset.mem_filter.mp (show x ∈ W from hx)).2
    simpa [hit, he, hz] using hle
  refine ⟨σ, hσ, W, size.trans hc, ?_⟩
  intro G H hG hH s hs hcl
  have edge {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
      G.Adj x y ∨ H.Adj x y := hcl hx hy hne
  by_cases allRow : ∀ x ∈ s, ∀ y ∈ s, a x = a y
  · left
    intro x hx y hy hne
    rcases edge hx hy hne with g | h
    · exact g
    · exact (hne (inj (hs hx) (hs hy) (Prod.ext (allRow x hx y hy) (hH h)))).elim
  · push_neg at allRow
    obtain ⟨x, hx, y, hy, hxy⟩ := allRow
    have col {z w : V} (hz : z ∈ s) (hw : w ∈ s) (hd : a z ≠ a w) :
        b (σ z) = b (σ w) := by
      rcases edge hz hw (fun h => hd (congrArg a h)) with g | h
      · exact (hd (hG g)).elim
      · exact hH h
    have cxy := col hx hy hxy
    have fixedCol (z : V) (hz : z ∈ s) : b (σ z) = b (σ x) := by
      by_cases e : a z = a x
      · exact (col hz hy (fun h => hxy (e.symm.trans h))).trans cxy.symm
      · exact col hz hx e
    right
    intro z hz w hw hne
    rcases edge hz hw hne with g | h
    · exact (hne (inj (hs hz) (hs hw)
        (Prod.ext (hG g) ((fixedCol z hz).trans (fixedCol w hw).symm)))).elim
    · exact h
```
