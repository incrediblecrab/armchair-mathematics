```lean
open scoped Matrix

noncomputable def poolingMatrix {V : Type} [Fintype V]
    (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => if r i j then 1 else if j ∈ secondNeighbors r i then -1 else 0

def poolCert {I : Type} [Fintype I] (M : Matrix I I ℚ) : Prop :=
  ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
    ∀ j, (∑ k, x k * M k j) ≤ 0

def poolHasInverse {I : Type} [Fintype I] (M : Matrix I I ℚ) : Prop := by
  classical
  exact ∃ A : Matrix I I ℚ, (∀ i j, 0 ≤ A i j) ∧ A * M = 1 ∧ M * A = 1

def poolNoInducedInverse {V : Type} (r : V → V → Prop) : Prop :=
  ∀ (U : Type) [Fintype U] [Nonempty U] (f : U ↪ V),
    ¬ poolHasInverse (poolingMatrix (fun i j => r (f i) (f j)))

private theorem pool_left_inverse {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℚ) (hoff : ∀ i j, j ≠ i → D i j ≤ 0)
    (hn : ¬ ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * D k j) ≤ 0) :
    ∃ C : Matrix I I ℚ, (∀ i j, 0 ≤ C i j) ∧ C * D = 1 := by
  classical
  let R (x : I → ℚ) (j : I) := ∑ k, x k * D k j
  have pos (i : I) (x : I → ℚ) (hx : ∀ k, 0 ≤ x k) (hi : 0 < x i)
      (ho : ∀ j, j ≠ i → R x j ≤ 0) : 0 < R x i := by
    by_contra! h
    apply hn
    refine ⟨x, hx, ⟨i, hi⟩, fun j => ?_⟩
    by_cases e : j = i
    · subst j
      exact h
    · exact ho j e
  have elim (s : Finset I) : ∀ i : I, ∃ x : I → ℚ,
      (∀ k, 0 ≤ x k) ∧ 0 < x i ∧ (∀ j, j ≠ i → R x j ≤ 0) ∧
      ∀ j ∈ s, j ≠ i → R x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      refine ⟨fun k => if k = i then 1 else 0, ?_, by simp, ?_, by simp⟩
      · intro k
        by_cases e : k = i <;> simp [e]
      · intro j h
        simpa [R, ite_mul] using hoff i j h
    | @insert p s hp ih =>
      intro i
      obtain ⟨u, hu, hup, huo, huz⟩ := ih p
      by_cases e : i = p
      · subst i
        refine ⟨u, hu, hup, huo, ?_⟩
        intro j hj hne
        exact huz j ((Finset.mem_insert.mp hj).resolve_left hne) hne
      · obtain ⟨x, hx, hxi, hxo, hxz⟩ := ih i
        let d := R u p
        let t := -R x p
        have hd : 0 < d := pos p u hu hup huo
        have ht : 0 ≤ t := neg_nonneg.mpr (hxo p (Ne.symm e))
        let w (k : I) := d * x k + t * u k
        have hw (j : I) : R w j = d * R x j + t * R u j := by
          simp only [w, R, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
        have hwp : R w p = 0 := by
          rw [hw]
          dsimp [t, d]
          ring
        refine ⟨w, fun k => add_nonneg (mul_nonneg hd.le (hx k))
          (mul_nonneg ht (hu k)), add_pos_of_pos_of_nonneg (mul_pos hd hxi)
          (mul_nonneg ht (hu i)), ?_, ?_⟩
        · intro j hji
          by_cases ej : j = p
          · subst j
            exact hwp.le
          · rw [hw]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le (hxo j hji))
              (mul_nonpos_of_nonneg_of_nonpos ht (huo j ej))
        · intro j hj hji
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hwp
          · have hjp : j ≠ p := fun h => hp (h ▸ hj)
            rw [hw, hxz j hj hji, huz j hj hjp]
            ring
  choose x hx hi ho hz using elim Finset.univ
  have hd (i : I) := pos i (x i) (hx i) (hi i) (ho i)
  let C : Matrix I I ℚ := fun i k => (R (x i) i)⁻¹ * x i k
  refine ⟨C, fun i k => mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i k), ?_⟩
  ext i j
  calc
    (C * D) i j = (R (x i) i)⁻¹ * R (x i) j := by
      change (∑ k, ((R (x i) i)⁻¹ * x i k) * D k j) =
        (R (x i) i)⁻¹ * ∑ k, x i k * D k j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = (1 : Matrix I I ℚ) i j := by
      by_cases h : i = j
      · subst j
        simp [(hd i).ne']
      · simp [h, hz i j (Finset.mem_univ _) (Ne.symm h)]

private theorem pool_induce_entry {U V : Type} [Fintype U] [Fintype V]
    (r : V → V → Prop) (g : U ↪ V) (i j : U) :
    poolingMatrix r (g i) (g j) ≤ poolingMatrix (fun a b => r (g a) (g b)) i j := by
  classical
  let s (a b : U) := r (g a) (g b)
  change poolingMatrix r (g i) (g j) ≤ poolingMatrix s i j
  by_cases e : r (g i) (g j)
  · have es : s i j := e
    simp [poolingMatrix, e, es]
  have es : ¬ s i j := e
  have mono (h : j ∈ secondNeighbors s i) : g j ∈ secondNeighbors r (g i) := by
    obtain ⟨hne, _, u, ha, hb⟩ := (template_mem_secondNeighbors _ _ _).mp h
    exact (template_mem_secondNeighbors _ _ _).mpr
      ⟨fun he => hne (g.injective he), e, g u, ha, hb⟩
  by_cases h : j ∈ secondNeighbors s i
  · simp [poolingMatrix, e, es, h, mono h]
  · by_cases h' : g j ∈ secondNeighbors r (g i) <;> simp [poolingMatrix, e, es, h, h']

private theorem pool_extend_row {U V : Type} [Fintype U] [Fintype V]
    (r : V → V → Prop) (g : U ↪ V)
    (hc : poolCert (poolingMatrix (fun i j => r (g i) (g j)))) :
    ∃ y : V → ℚ, (∀ a, 0 ≤ y a) ∧ (∃ a, 0 < y a) ∧
      ∀ j : U, (∑ a, y a * poolingMatrix r a (g j)) ≤ 0 := by
  classical
  obtain ⟨v, h0, ⟨i, hi⟩, hv⟩ := hc
  let p (a : V) (b : U) := if g b = a then v b else 0
  let y (a : V) := ∑ b, p a b
  have nn (a : V) (b : U) : 0 ≤ p a b := by
    by_cases e : g b = a <;> simp [p, e, h0]
  have mass (f : V → ℚ) : (∑ a, y a * f a) = ∑ b, v b * f (g b) := by
    simp only [y, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [p, ite_mul]
  refine ⟨y, fun a => Finset.sum_nonneg fun b _ => nn a b, ⟨g i, ?_⟩, ?_⟩
  · have h := Finset.single_le_sum (fun b _ => nn (g i) b) (Finset.mem_univ i)
    exact hi.trans_le (by simpa only [p, if_pos rfl, y] using h)
  · intro j
    rw [mass (fun a => poolingMatrix r a (g j))]
    exact (Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (pool_induce_entry r g b j) (h0 b)).trans (hv j)

theorem pool_cert_of_no_induced_inverse {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) (hn : poolNoInducedInverse r) :
    poolCert (poolingMatrix r) := by
  classical
  suffices H : ∀ n : ℕ, ∀ (W : Type) [Fintype W] [Nonempty W] (s : W → W → Prop),
      Fintype.card W = n → IsOriented s → poolNoInducedInverse s →
        poolCert (poolingMatrix s) from H _ V r rfl hr hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W instW neW s hcard hs hfree
    rcases subsingleton_or_nontrivial W with ht | ht
    · letI : Subsingleton W := ht
      obtain ⟨a⟩ := neW
      refine ⟨fun _ => 1, fun _ => zero_le_one, ⟨a, zero_lt_one⟩, ?_⟩
      intro j
      apply Finset.sum_nonpos
      intro i _
      have e : ¬ s i j := fun hij =>
        hs.loopless i (by simpa only [Subsingleton.elim j i] using hij)
      by_cases h : j ∈ secondNeighbors s i <;> simp [poolingMatrix, e, h]
    · letI : Nontrivial W := ht
      have rows (z : W) : ∃ y : W → ℚ, (∀ i, 0 ≤ y i) ∧ (∃ i, 0 < y i) ∧
          ∀ j, j ≠ z → (∑ i, y i * poolingMatrix s i j) ≤ 0 := by
        let T := {i : W // i ≠ z}
        obtain ⟨a, ha⟩ := exists_ne z
        letI : Nonempty T := ⟨⟨a, ha⟩⟩
        let g : T ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
        have hns : ¬ Function.Surjective g := by
          intro h
          obtain ⟨k, hk⟩ := h z
          exact k.2 hk
        have small : Fintype.card T < n := by
          rw [← hcard]
          first
          | exact Fintype.card_lt_of_injective_not_surjective g g.injective hns
          | exact Fintype.card_lt_of_injective_not_surjective g.injective hns
          | change Fintype.card {i : W // i ≠ z} < Fintype.card W
            have hz : ¬ z ≠ z := by simp
            exact?
        have hsub : poolNoInducedInverse (fun i j : T => s (g i) (g j)) := by
          intro U _ _ f
          exact hfree U (f.trans g)
        have hor : IsOriented (fun i j : T => s (g i) (g j)) :=
          ⟨fun i => hs.loopless _, fun {_ _} h => hs.asymmetric h⟩
        have hc := ih _ small T _ rfl hor hsub
        obtain ⟨y, hy, hp, hj⟩ := pool_extend_row s g hc
        exact ⟨y, hy, hp, fun j h => hj (⟨j, h⟩ : T)⟩
      choose y hy hp ho using rows
      let Y : Matrix W W ℚ := y
      let M := poolingMatrix s
      by_contra hnone
      have hnD : ¬ poolCert (Y * M) := by
        rintro ⟨x, hx, ⟨z, hz⟩, hc⟩
        obtain ⟨i, hi⟩ := hp z
        let X : Matrix Unit W ℚ := fun _ k => x k
        have nn (k j : W) : 0 ≤ x k * Y k j := mul_nonneg (hx k) (hy k j)
        apply hnone
        refine ⟨(X * Y) (), fun j => Finset.sum_nonneg fun k _ => nn k j, ⟨i, ?_⟩, ?_⟩
        · exact lt_of_lt_of_le (mul_pos hz hi)
            (Finset.single_le_sum (fun k _ => nn k i) (Finset.mem_univ z))
        · intro j
          change ((X * Y) * M) () j ≤ 0
          rw [Matrix.mul_assoc]
          exact hc j
      obtain ⟨C, hC, hCD⟩ := pool_left_inverse (Y * M) ho hnD
      have hL : (C * Y) * M = 1 := by rw [Matrix.mul_assoc, hCD]
      apply hfree W (Function.Embedding.refl W)
      exact ⟨C * Y, fun i j => Finset.sum_nonneg fun k _ =>
        mul_nonneg (hC i k) (hy k j), hL, mul_eq_one_comm.mp hL⟩

private theorem pool_weighted_gap {V : Type} [Fintype V]
    (r : V → V → Prop) (i : V) (w : V → ℚ) :
    (∑ j, poolingMatrix r i j * w j) =
      (∑ j ∈ firstNeighbors r i, w j) - ∑ j ∈ secondNeighbors r i, w j := by
  classical
  have hf (s : Finset V) :
      (∑ j ∈ s, w j) = ∑ j : V, if j ∈ s then w j else 0 := by
    have he : Finset.univ.filter (fun j => j ∈ s) = s := by ext j; simp
    rw [← Finset.sum_filter, he]
  rw [hf (firstNeighbors r i), hf (secondNeighbors r i), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : r i j
  · have hs : j ∉ secondNeighbors r i :=
      fun hs => ((template_mem_secondNeighbors _ _ _).mp hs).2.1 h
    simp [poolingMatrix, firstNeighbors, h, hs]
  · by_cases hs : j ∈ secondNeighbors r i <;> simp [poolingMatrix, firstNeighbors, h, hs]

theorem pool_good_of_no_induced_inverse {V : Type} [Fintype V] [Nonempty V]
    (r : V → V → Prop) (hr : IsOriented r) (hn : poolNoInducedInverse r) :
    ∃ v, (firstNeighbors r v).card ≤ (secondNeighbors r v).card := by
  classical
  obtain ⟨x, hx, ⟨i, hi⟩, hc⟩ := pool_cert_of_no_induced_inverse r hr hn
  by_contra! hbad
  let X : Matrix Unit V ℚ := fun _ k => x k
  let E : Matrix V Unit ℚ := fun _ _ => 1
  have hrow (k : V) : 0 < (poolingMatrix r * E) k () := by
    change 0 < ∑ j, poolingMatrix r k j * (1 : ℚ)
    rw [pool_weighted_gap r k (fun _ => 1)]
    have hk : ((secondNeighbors r k).card : ℚ) < ((firstNeighbors r k).card : ℚ) := by
      exact_mod_cast hbad k
    simpa using sub_pos.mpr hk
  have hpos : 0 < (X * (poolingMatrix r * E)) () () :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hx k) (hrow k).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hrow i)⟩
  rw [← Matrix.mul_assoc] at hpos
  have hle : ((X * poolingMatrix r) * E) () () ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k) zero_le_one
  exact (not_lt_of_ge hle) hpos
```
