```lean
open scoped BigOperators

private def portCollisionRow {V : Type*} [DecidableEq V]
    (R B : V → Finset V) (σ : Equiv.Perm V) (x : V) : ℕ :=
  ∑ y ∈ (R x).erase x, if σ y ∈ B (σ x) then 1 else 0

private theorem port_collision_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (R B : V → Finset V) (b : ℕ) (hb : ∀ z, (B z).card ≤ b) (x : V) :
    (Fintype.card V - 1) * (∑ σ : Equiv.Perm V, portCollisionRow R B σ x) ≤
      (R x).card * (Fintype.card (Equiv.Perm V) * b) := by
  classical
  let n := Fintype.card V
  let N := Fintype.card (Equiv.Perm V)
  let hit (σ : Equiv.Perm V) (y : V) : ℕ := if σ y ∈ B (σ x) then 1 else 0
  let T (y : V) := ∑ σ : Equiv.Perm V, hit σ y
  have same (y z : V) (hy : y ≠ x) (hz : z ≠ x) : T y = T z := by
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
      T y = ∑ σ : Equiv.Perm V, hit (p σ) y :=
        (Equiv.sum_comp p (fun σ : Equiv.Perm V => hit σ y)).symm
      _ = T z := by
        apply Finset.sum_congr rfl
        intro σ _
        change (if σ (e y) ∈ B (σ (e x)) then (1 : ℕ) else 0) =
          (if σ z ∈ B (σ x) then 1 else 0)
        rw [ex, ey]
  have point (σ : Equiv.Perm V) : (∑ z ∈ Finset.univ.erase x, hit σ z) ≤ b := by
    let E := (Finset.univ.erase x).filter (fun z => σ z ∈ B (σ x))
    have hmap : E.image σ ⊆ B (σ x) := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      exact (Finset.mem_filter.mp hz).2
    calc
      (∑ z ∈ Finset.univ.erase x, hit σ z) = ∑ _z ∈ E, (1 : ℕ) := by
        simp only [E, hit, Finset.sum_filter]
      _ = E.card := by simp
      _ = (E.image σ).card := (Finset.card_image_of_injective E σ.injective).symm
      _ ≤ b := (Finset.card_le_card hmap).trans (hb (σ x))
  have pairBound (y : V) (hy : y ≠ x) : (n - 1) * T y ≤ N * b := by
    calc
      (n - 1) * T y = ∑ _z ∈ Finset.univ.erase x, T y := by
        simp [n, Finset.card_erase_of_mem (Finset.mem_univ x)]
      _ = ∑ z ∈ Finset.univ.erase x, T z :=
        Finset.sum_congr rfl fun z hz => same y z hy (Finset.mem_erase.mp hz).1
      _ = ∑ σ : Equiv.Perm V, ∑ z ∈ Finset.univ.erase x, hit σ z := by
        unfold T
        rw [Finset.sum_comm]
      _ ≤ ∑ _σ : Equiv.Perm V, b := Finset.sum_le_sum fun σ _ => point σ
      _ = N * b := by simp [N]
  calc
    _ = ∑ y ∈ (R x).erase x, (n - 1) * T y := by
      dsimp only [T, hit, portCollisionRow]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _y ∈ (R x).erase x, N * b := Finset.sum_le_sum fun y hy =>
      pairBound y (Finset.mem_erase.mp hy).1
    _ = ((R x).erase x).card * (N * b) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.erase_subset _ _))

/-- Clique-safe superposition without a bound on component size. In particular,
the first factor can be an already assembled, connected overlay. Charge a blue
edge against a red edge or two-step walk, and a red edge against a blue
two-step walk. The exceptional vertex budget is independent of the order of
either graph and holds even when the allowed permutations are chosen to
control independent sets. -/
theorem clique_safe_degree_overlay
    {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (d e : ℕ)
    (hn : 2 ≤ Fintype.card V)
    (hd : ∀ x, ((Finset.univ : Finset V).filter (G.Adj x)).card ≤ d)
    (he : ∀ x, ((Finset.univ : Finset V).filter (H.Adj x)).card ≤ e)
    (good : Finset (Equiv.Perm V))
    (hgood : Fintype.card (Equiv.Perm V) ≤ 2 * good.card) :
    ∃ σ ∈ good, ∃ W : Finset V,
      Fintype.card V - W.card ≤ 4 * (d * e * (1 + d + e)) ∧
      ∀ s : Set V, s ⊆ (W : Set V) →
        (G ⊔ H.comap (σ : V → V)).IsClique s →
        G.IsClique s ∨ (H.comap (σ : V → V)).IsClique s := by
  classical
  let R (x : V) := (Finset.univ : Finset V).filter (G.Adj x)
  let B (x : V) := (Finset.univ : Finset V).filter (H.Adj x)
  let R₂ (x : V) := R x ∪ (R x).biUnion R
  let B₂ (x : V) := (B x).biUnion B
  have hr (x : V) : (R x).card ≤ d := hd x
  have hb (x : V) : (B x).card ≤ e := he x
  have twoHop (U : V → Finset V) (a : ℕ) (ha : ∀ y, (U y).card ≤ a) (x : V) :
      ((U x).biUnion U).card ≤ a * a := calc
    _ ≤ ∑ y ∈ U x, (U y).card := by
      first
      | exact Finset.card_biUnion_le
      | exact Finset.card_biUnion_le _ _
      | exact?
    _ ≤ ∑ _y ∈ U x, a := Finset.sum_le_sum fun y _ => ha y
    _ = (U x).card * a := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (ha x)
  have hr₂ (x : V) : (R₂ x).card ≤ d + d*d :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hr x) (twoHop R d hr x))
  have hb₂ (x : V) : (B₂ x).card ≤ e*e := twoHop B e hb x
  let n := Fintype.card V
  let N := Fintype.card (Equiv.Perm V)
  let M := d * e * (1 + d + e)
  let cost (σ : Equiv.Perm V) (x : V) :=
    portCollisionRow R₂ B σ x + portCollisionRow R B₂ σ x
  let K (σ : Equiv.Perm V) := ∑ x : V, cost σ x
  have row (x : V) : (n - 1) * (∑ σ : Equiv.Perm V, cost σ x) ≤ N * M := by
    dsimp only [cost]
    rw [Finset.sum_add_distrib, Nat.mul_add]
    calc
      _ ≤ (d + d*d) * (N * e) + d * (N * (e*e)) :=
        Nat.add_le_add
          ((port_collision_row_sum R₂ B e hb x).trans
            (Nat.mul_le_mul_right _ (hr₂ x)))
          ((port_collision_row_sum R B₂ (e*e) hb₂ x).trans
            (Nat.mul_le_mul_right _ (hr x)))
      _ = N * M := by dsimp only [M]; ring
  have total : (n - 1) * (∑ σ : Equiv.Perm V, K σ) ≤ n * (N * M) := calc
    _ = ∑ x : V, (n - 1) * (∑ σ : Equiv.Perm V, cost σ x) := by
      dsimp only [K]
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _x : V, N * M := Finset.sum_le_sum fun x _ => row x
    _ = n * (N * M) := by simp [n]
  obtain ⟨σ, hσ, hc⟩ : ∃ σ ∈ good, K σ ≤ 4*M := by
    have hn₂ : 2 ≤ n := hn
    have hn' : n ≤ 2 * (n - 1) := by omega
    have sub : (∑ σ ∈ good, K σ) ≤ ∑ σ : Equiv.Perm V, K σ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
        (fun _ _ _ => Nat.zero_le _)
    have lim : (n - 1) * (∑ σ ∈ good, K σ) ≤ (n - 1) * (good.card * (4*M)) := calc
      _ ≤ (n - 1) * (∑ σ : Equiv.Perm V, K σ) := Nat.mul_le_mul_left _ sub
      _ ≤ n * (N * M) := total
      _ ≤ (2 * (n - 1)) * ((2 * good.card) * M) :=
        Nat.mul_le_mul hn' (Nat.mul_le_mul_right M hgood)
      _ = _ := by ring
    have avg : (∑ σ ∈ good, K σ) ≤ good.card * (4*M) := by
      by_contra! h
      exact (not_lt_of_ge lim) (Nat.mul_lt_mul_of_pos_left h (by omega))
    have hp : 0 < Fintype.card (Equiv.Perm V) := Fintype.card_pos
    have hg : 0 < good.card := by omega
    by_contra! hbad
    have low : good.card * (4*M + 1) ≤ ∑ σ ∈ good, K σ := calc
      _ = ∑ _σ ∈ good, (4*M + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum fun τ hτ => hbad τ hτ
    rw [Nat.mul_succ] at low
    omega
  let W := (Finset.univ : Finset V).filter (fun x => cost σ x = 0)
  let D := (Finset.univ : Finset V) \ W
  have size : n - W.card ≤ K σ := calc
    n - W.card = D.card := by
      symm
      simpa [D, n] using Finset.card_sdiff_of_subset (Finset.subset_univ W)
    _ = ∑ _x ∈ D, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ D, cost σ x := by
      apply Finset.sum_le_sum
      intro x hx
      have hk : cost σ x ≠ 0 := fun h =>
        (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    _ ≤ K σ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      (fun _ _ _ => Nat.zero_le _)
  have pays {U T : V → Finset V} {x y : V} (hy : y ≠ x)
      (hu : y ∈ U x) (ht : σ y ∈ T (σ x)) : 1 ≤ portCollisionRow U T σ x := by
    have h := Finset.single_le_sum
      (f := fun z : V => if σ z ∈ T (σ x) then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hy, hu⟩)
    simpa only [portCollisionRow, if_pos ht] using h
  have red {x y : V} (h : G.Adj x y) : y ∈ R x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have blue {x y : V} (h : H.Adj x y) : y ∈ B x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  refine ⟨σ, hσ, W, size.trans hc, ?_⟩
  intro s hs hcl
  have edge {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
      G.Adj x y ∨ H.Adj (σ x) (σ y) := hcl hx hy hne
  have noMix {x y z : V} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
      (g : G.Adj x y) (h : H.Adj (σ x) (σ z)) : False := by
    have hyx : y ≠ x := by rintro rfl; simpa using g
    have hzx : z ≠ x := by rintro rfl; simpa using h
    have hzero : cost σ x = 0 :=
      (Finset.mem_filter.mp (show x ∈ W from hs hx)).2
    change portCollisionRow R₂ B σ x + portCollisionRow R B₂ σ x = 0 at hzero
    have dieR (ht : z ∈ R₂ x) : False := by
      have hpay : 1 ≤ portCollisionRow R₂ B σ x := pays hzx ht (blue h)
      omega
    by_cases eyz : y = z
    · exact dieR (Finset.mem_union.mpr (Or.inl (eyz ▸ red g)))
    · rcases edge hy hz eyz with gyz | byz
      · exact dieR (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨y, red g, red gyz⟩)))
      · have hbzy : H.Adj (σ z) (σ y) := byz.symm
        have ht : σ y ∈ B₂ (σ x) :=
          Finset.mem_biUnion.mpr ⟨σ z, blue h, blue hbzy⟩
        have hpay : 1 ≤ portCollisionRow R B₂ σ x := pays hyx (red g) ht
        omega
  by_cases hred : ∃ u ∈ s, ∃ v ∈ s, G.Adj u v
  · obtain ⟨u, hu, v, hv, guv⟩ := hred
    have incident (z : V) (hz : z ∈ s) : ∃ w ∈ s, G.Adj z w := by
      by_cases ez : z = u
      · subst z
        exact ⟨v, hv, guv⟩
      · rcases edge hu hz ez.symm with gz | bz
        · exact ⟨u, hu, gz.symm⟩
        · exact (noMix hu hv hz guv bz).elim
    left
    intro z hz w hw hne
    rcases edge hz hw hne with gz | bz
    · exact gz
    · obtain ⟨a, ha, ga⟩ := incident z hz
      exact (noMix hz ha hw ga bz).elim
  · right
    intro x hx y hy hne
    exact (edge hx hy hne).resolve_left (fun g => hred ⟨x, hx, y, hy, g⟩)
```
