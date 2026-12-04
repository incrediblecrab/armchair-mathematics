```lean
/-- In an overlay of independently chosen layers, mark the vertex opposite any
edge whose two sides belong to other layers. Deleting the marks hits every
mixed triangle. The bound uses only the one-edge frequencies of the layers. -/
theorem independent_layer_mixed_triangle_repair
    {I S V : Type*} [Fintype I] [Fintype S] [Fintype V]
    [DecidableEq I] [DecidableEq V]
    (N : S → V → Finset V) (D A : ℕ)
    (hD : ∀ s x, (N s x).card ≤ D)
    (hA : ∀ y z, ((Finset.univ : Finset S).filter (fun s => z ∈ N s y)).card ≤ A) :
    ∃ B : (I → S) → Finset V,
      (∀ (f : I → S) (i j k : I) (x y z : V),
        i ≠ j → i ≠ k → y ∈ N (f j) x → z ∈ N (f k) x →
        z ∈ N (f i) y → x ∈ B f) ∧
      Fintype.card S * (∑ f : I → S, (B f).card) ≤
        Fintype.card (I → S) * Fintype.card I * Fintype.card V *
          A * (((Fintype.card I - 1) * D) ^ 2) := by
  classical
  let L := (Fintype.card I - 1) * D
  let W (f : I → S) (i : I) (x : V) : Finset V :=
    (Finset.univ.erase i).biUnion fun j => N (f j) x
  let hit (f : I → S) (i : I) (x : V) (s : S) : ℕ :=
    ∑ y ∈ W f i x, ∑ z ∈ W f i x, if z ∈ N s y then 1 else 0
  let B (f : I → S) : Finset V :=
    Finset.univ.filter fun x => 0 < ∑ i : I, hit f i x (f i)
  refine ⟨B, ?_, ?_⟩
  · intro f i j k x y z hij hik hy hz hyz
    have hyW : y ∈ W f i x := Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩, hy⟩
    have hzW : z ∈ W f i x := Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ _⟩, hz⟩
    have hzle : 1 ≤ ∑ w ∈ W f i x, if w ∈ N (f i) y then (1 : ℕ) else 0 := by
      calc
        1 = (if z ∈ N (f i) y then (1 : ℕ) else 0) := by simp [hyz]
        _ ≤ _ := Finset.single_le_sum
          (f := fun w => if w ∈ N (f i) y then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hzW
    have hyle : 1 ≤ hit f i x (f i) := hzle.trans (Finset.single_le_sum
      (f := fun u => ∑ w ∈ W f i x, if w ∈ N (f i) u then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) hyW)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyle.trans (Finset.single_le_sum
      (f := fun a => hit f a x (f a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))⟩
  · have hB (f : I → S) : (B f).card ≤ ∑ i : I, ∑ x : V, hit f i x (f i) := by
      calc
        (B f).card = ∑ _x ∈ B f, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ B f, ∑ i : I, hit f i x (f i) := by
          apply Finset.sum_le_sum
          intro x hx
          exact (Finset.mem_filter.mp hx).2
        _ ≤ ∑ x : V, ∑ i : I, hit f i x (f i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => Nat.zero_le _)
        _ = _ := Finset.sum_comm
    have hW (f : I → S) (i : I) (x : V) : (W f i x).card ≤ L := by
      calc
        (W f i x).card ≤ ∑ j ∈ Finset.univ.erase i, (N (f j) x).card := by
          dsimp only [W]
          apply Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Finset.univ.erase i, D := Finset.sum_le_sum fun j _ => hD (f j) x
        _ = L := by simp [L, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hedge (y z : V) :
        (∑ s : S, if z ∈ N s y then (1 : ℕ) else 0) ≤ A := by
      calc
        _ = ∑ _s ∈ (Finset.univ.filter fun s : S => z ∈ N s y), (1 : ℕ) := by
          rw [Finset.sum_filter]
        _ ≤ A := by simpa using hA y z
    have hhit (f : I → S) (i : I) (x : V) : (∑ s : S, hit f i x s) ≤ L ^ 2 * A := by
      calc
        _ = ∑ y ∈ W f i x, ∑ z ∈ W f i x,
              ∑ s : S, if z ∈ N s y then (1 : ℕ) else 0 := by
          dsimp only [hit]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ ≤ ∑ _y ∈ W f i x, ∑ _z ∈ W f i x, A :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => hedge y z
        _ = (W f i x).card ^ 2 * A := by simp [pow_two, nsmul_eq_mul, Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_right A (pow_le_pow_left' (hW f i x) 2)
    have hup (f : I → S) (i : I) (s : S) (x : V) :
        W (Function.update f i s) i x = W f i x := by
      ext y
      simp only [W, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor <;> rintro ⟨j, hj, h⟩ <;> refine ⟨j, hj, ?_⟩ <;>
        simpa [Function.update, hj] using h
    have hslot (i : I) (x : V) :
        Fintype.card S * (∑ f : I → S, hit f i x (f i)) ≤
          Fintype.card (I → S) * (L ^ 2 * A) := by
      let sw (p : (I → S) × S) : (I → S) × S := (Function.update p.1 i p.2, p.1 i)
      have hinv : Function.Involutive sw := by
        rintro ⟨f, s⟩
        apply Prod.ext
        · funext j
          by_cases hj : j = i
          · subst j
            simp [sw]
          · simp [sw, Function.update, hj]
        · simp [sw]
      let e : ((I → S) × S) ≃ ((I → S) × S) := ⟨sw, sw, hinv, hinv⟩
      let g (p : (I → S) × S) := hit p.1 i x (p.1 i)
      calc
        _ = ∑ p : (I → S) × S, g p := by
          simp [g, Fintype.sum_prod_type, nsmul_eq_mul, Finset.mul_sum]
        _ = ∑ p : (I → S) × S, g (e p) := (Equiv.sum_comp e g).symm
        _ = ∑ f : I → S, ∑ s : S, hit f i x s := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro f _
          apply Finset.sum_congr rfl
          intro s _
          change hit (Function.update f i s) i x (Function.update f i s i) = hit f i x s
          simp only [Function.update_self, hit, hup]
        _ ≤ ∑ _f : I → S, L ^ 2 * A := Finset.sum_le_sum fun f _ => hhit f i x
        _ = _ := by simp [nsmul_eq_mul]
    have hr : (∑ f : I → S, ∑ i : I, ∑ x : V, hit f i x (f i)) =
        ∑ i : I, ∑ x : V, ∑ f : I → S, hit f i x (f i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    calc
      _ ≤ Fintype.card S * (∑ f : I → S, ∑ i : I, ∑ x : V, hit f i x (f i)) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun f _ => hB f)
      _ = ∑ i : I, ∑ x : V, Fintype.card S * (∑ f : I → S, hit f i x (f i)) := by
        rw [hr]
        simp only [Finset.mul_sum]
      _ ≤ ∑ _i : I, ∑ _x : V, Fintype.card (I → S) * (L ^ 2 * A) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => hslot i x
      _ = _ := by simp [L, nsmul_eq_mul] <;> ring
```
