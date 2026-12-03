```lean
namespace DeletionAlternative

open _root_.Problem.Problem

variable {V : Type} [Fintype V]

def act (A : V → V → ℚ) (x : V → ℚ) (i : V) : ℚ :=
  ∑ j, A i j * x j

def op (A : V → V → ℚ) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun := act A
  map_add' x y := by
    funext i
    simp [act, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    change (∑ j, A i j * (c * x j)) = c * ∑ j, A i j * x j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem strict_coordinates (R : V → V → ℚ)
    (off : ∀ i j, i ≠ j → R i j ≤ 0) (w : V → ℚ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∀ i, 0 < act R w i) : ∀ i, 0 < w i := by
  intro i
  by_contra! hn
  have hz := le_antisymm hn (hw i)
  have h : act R w i ≤ 0 := by
    apply Finset.sum_nonpos
    intro j _
    by_cases e : i = j
    · subst j
      simp [hz]
    · exact mul_nonpos_of_nonpos_of_nonneg (off i j e) (hw j)
  exact (not_lt_of_ge h) (hs i)

variable [Nonempty V]

theorem minimum_principle (R : V → V → ℚ)
    (off : ∀ i j, i ≠ j → R i j ≤ 0) (w : V → ℚ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, 0 < act R w i)
    (x : V → ℚ) (hx : ∀ i, 0 ≤ act R x i) : ∀ i, 0 ≤ x i := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset V)
    (fun i => x i / w i) Finset.univ_nonempty
  let c := x k / w k
  have hle (j : V) : c * w j ≤ x j :=
    (le_div_iff₀ (hw j)).mp (hk j (Finset.mem_univ _))
  have he : c * w k = x k := div_mul_cancel₀ _ (hw k).ne'
  have hb : act R x k ≤ c * act R w k := by
    unfold act
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : k = j
    · subst j
      calc
        R k k * x k = R k k * (c * w k) := congrArg (R k k * ·) he.symm
        _ = _ := by ring
    · calc
        R k j * x j ≤ R k j * (c * w j) :=
          mul_le_mul_of_nonpos_left (hle j) (off k j h)
        _ = _ := by ring
  have hc : 0 ≤ c := by
    by_contra! h
    exact (not_lt_of_ge ((hx k).trans hb)) (mul_neg_of_neg_of_pos h (hs k))
  exact fun j => (mul_nonneg hc (hw j).le).trans (hle j)

theorem separator_gap (M Y R : V → V → ℚ)
    (hR : ∀ d j, R d j = ∑ i, Y d i * M i j)
    (hy : ∀ d i, 0 ≤ Y d i) (hmass : ∀ d, ∃ i, 0 < Y d i)
    (off : ∀ d j, d ≠ j → R d j ≤ 0)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ d, 0 < act R w d) :
    ∃ x : V → ℚ, (∀ i, 0 < x i) ∧ ∀ i, act M x i = 1 := by
  classical
  have hwp := strict_coordinates R off w hw hs
  have comp (x : V → ℚ) (d : V) : act R x d = act Y (act M x) d := by
    unfold act
    simp_rw [hR, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  let L := op M
  have kn {z : V → ℚ} (hz : L z = 0) : ∀ i, 0 ≤ z i := by
    apply minimum_principle R off w hwp hs
    intro i
    change act M z = 0 at hz
    rw [comp, hz]
    simp [act]
  have inj : Function.Injective L := by
    intro a b hab
    have h₁ : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have h₂ : L (b - a) = 0 := by rw [map_sub, hab, sub_self]
    funext i
    have p := kn h₁ i
    have q := kn h₂ i
    change 0 ≤ a i - b i at p
    change 0 ≤ b i - a i at q
    linarith
  have surj : Function.Surjective L := by
    first
    | exact (LinearMap.injective_iff_surjective L).mp inj
    | exact (FiniteDimensional.injective_iff_surjective L).mp inj
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl L).mp inj
    | exact?
  obtain ⟨x, hx⟩ := surj (fun _ => 1)
  change act M x = (fun _ => 1) at hx
  have hRx (i : V) : 0 < act R x i := by
    rw [comp, hx]
    obtain ⟨j, hj⟩ := hmass i
    simpa [act] using
      (Finset.sum_pos' (s := (Finset.univ : Finset V)) (fun k _ => hy i k)
        ⟨j, Finset.mem_univ _, hj⟩)
  have hxn := minimum_principle R off w hwp hs x (fun i => (hRx i).le)
  exact ⟨x, strict_coordinates R off x hxn hRx, fun i => congrFun hx i⟩

theorem clear_positive (x : V → ℚ) (hx : ∀ i, 0 < x i) :
    ∃ (L : ℕ) (u : V → ℕ), 0 < L ∧ (∀ i, 0 < u i) ∧
      ∀ i, (u i : ℚ) = (L : ℚ) * x i := by
  classical
  let L := ∏ i, (x i).den
  have hL : 0 < L := Finset.prod_pos (fun i _ => (x i).den_pos)
  have single (i : V) : ∃ u : ℕ, (u : ℚ) = (L : ℚ) * x i := by
    have hd : (x i).den ∣ L :=
      Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hd
    have eqn : x i * ((x i).den : ℚ) = ((x i).num : ℚ) := by
      first
      | exact Rat.mul_den_eq_num _
      | exact (eq_div_iff (by exact_mod_cast (x i).den_pos.ne')).mp
          (Rat.num_div_den _).symm
      | exact?
    have npos : (0 : ℚ) < ((x i).num : ℚ) := by
      rw [← eqn]
      exact mul_pos (hx i) (by exact_mod_cast (x i).den_pos)
    have hn : (0 : ℤ) ≤ (x i).num := by exact_mod_cast npos.le
    have en : ((x i).num.toNat : ℚ) = ((x i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    refine ⟨k * (x i).num.toNat, ?_⟩
    rw [Nat.cast_mul, en, hk, Nat.cast_mul, ← eqn]
    ring
  choose u hu using single
  refine ⟨L, u, hL, fun i => ?_, hu⟩
  have h : (0 : ℚ) < (u i : ℚ) := by
    rw [hu]
    exact mul_pos (by exact_mod_cast hL) (hx i)
  exact_mod_cast h

theorem graph_action (r : V → V → Prop) (x : V → ℚ) (i : V) :
    act (fun a b => (signedNeighbor r a b : ℚ)) x i =
      (firstNeighbors r i).sum x - (secondNeighbors r i).sum x := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * x j =
      (if j ∈ firstNeighbors r i then x j else 0) -
      (if j ∈ secondNeighbors r i then x j else 0) := by
    by_cases hf : j ∈ firstNeighbors r i <;>
      by_cases hs : j ∈ secondNeighbors r i <;> simp [signedNeighbor, hf, hs]
  have filt (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by
    ext j
    simp
  simp only [act, he, Finset.sum_sub_distrib, ← Finset.sum_filter, filt]

theorem notP_of_deletion_separator (r : V → V → Prop) (hr : IsOriented r)
    (Y R : V → V → ℚ)
    (hR : ∀ d j, R d j = ∑ i, Y d i * (signedNeighbor r i j : ℚ))
    (hy : ∀ d i, 0 ≤ Y d i) (hmass : ∀ d, ∃ i, 0 < Y d i)
    (off : ∀ d j, d ≠ j → R d j ≤ 0)
    (w : V → ℚ) (hw : ∀ i, 0 ≤ w i) (hs : ∀ d, 0 < act R w d) : ¬ P := by
  classical
  obtain ⟨x, hx, hMx⟩ := separator_gap _ Y R hR hy hmass off w hw hs
  obtain ⟨L, u, hL, hu, he⟩ := clear_positive x hx
  apply notP_of_weighted_gap hr u hu
  intro i
  have hi := hMx i
  rw [graph_action] at hi
  have hg : (secondNeighbors r i).sum x < (firstNeighbors r i).sum x := by
    linarith
  have hsum (s : Finset V) : ((s.sum u : ℕ) : ℚ) = (L : ℚ) * s.sum x := by
    rw [Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact he j
  have hh : (((secondNeighbors r i).sum u : ℕ) : ℚ) <
      (((firstNeighbors r i).sum u : ℕ) : ℚ) := by
    rw [hsum, hsum]
    exact mul_lt_mul_of_pos_left hg (by exact_mod_cast hL)
  exact_mod_cast hh

end DeletionAlternative
```
