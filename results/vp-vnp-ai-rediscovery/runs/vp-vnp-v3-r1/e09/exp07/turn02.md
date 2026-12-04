```lean
theorem tri_uncovered_port {m : ℕ} (ports : Fin m → Finset (Fin m × Fin 3))
    (hd : ∀ i, (ports i).card ≤ 2) (s : Finset (Fin m)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j : Fin 3, (i,j) ∉ s.biUnion ports := by
  classical
  by_contra! h
  have hsub : s ×ˢ (Finset.univ : Finset (Fin 3)) ⊆ s.biUnion ports := by
    rintro ⟨i,j⟩ hij
    exact h i (Finset.mem_product.mp hij).1 j
  have h₁ := Finset.card_le_card hsub
  have h₂ : (s.biUnion ports).card ≤ ∑ _i ∈ s, 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hd i)
  simp at h₁ h₂
  have hp := Finset.card_pos.mpr hs
  omega

theorem tri_diag_independent {K : Type} [Field K] {m : ℕ}
    (ports : Fin m → Finset (Fin m × Fin 3)) (hd : ∀ i, (ports i).card ≤ 2)
    (D : Fin m → (Fin m × Fin 3) → K)
    (hD : ∀ i w, w ∉ ports i → D i w = 0) :
    LinearIndependent K
      (fun (i : Fin m) (w : Fin m × Fin 3) => (if w.1 = i then 1 else 0) - D i w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter (fun a => c a ≠ 0)
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨k, hk, j, hj⟩ := tri_uncovered_port ports hd s ⟨i, his⟩
  have hz (a : Fin m) : c a * D a (k,j) = 0 := by
    by_cases ha : c a = 0
    · simp [ha]
    · have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hn : (k,j) ∉ ports a := fun hw => hj (Finset.mem_biUnion.mpr ⟨a, has, hw⟩)
      simp [hD a _ hn]
  have he := congrFun hc (k,j)
  have hk0 : c k = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, hz, mul_ite] using he
  exact (Finset.mem_filter.mp hk).2 hk0

def TriNear (K : Type) [Field K] (m t : ℕ) : Prop :=
  ∃ (ports : (Fin 3 → Fin m) → Finset (Fin m × Fin 3))
    (D : (Fin 3 → Fin m) → (Fin m × Fin 3) → K)
    (B : (Fin 3 → Fin m) → Fin t → K) (A : Fin t → (Fin m × Fin 3) → K),
    (∀ e, (ports e).card ≤ 2) ∧ (∀ e w, w ∉ ports e → D e w = 0) ∧
    ∀ e w, (if w.1 = e w.2 then 1 else 0) - D e w = ∑ j, B e j * A j w

theorem tri_near_lower {K : Type} [Field K] {m t : ℕ} (h : TriNear K m t) : m ≤ t := by
  classical
  obtain ⟨ports, D, B, A, hc, hz, he⟩ := h
  let L : (Fin t → K) →ₗ[K] ((Fin m × Fin 3) → K) :=
    { toFun := fun c => ∑ j, c j • A j
      map_add' := by intro x y; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro x y; simp [Finset.smul_sum, smul_smul] }
  have hi := tri_diag_independent (fun i => ports (fun _ => i))
    (fun i => hc (fun _ => i)) (fun i => D (fun _ => i)) (fun i => hz (fun _ => i))
  have hi' : LinearIndependent K (L ∘ (fun (i : Fin m) => B (fun _ => i))) := by
    convert hi using 1
    funext i w
    simpa [L, Function.comp_def, Finset.sum_apply] using (he (fun _ => i) w).symm
  simpa using (LinearIndependent.of_comp L hi').fintype_card_le_finrank

theorem tri_near_upper (K : Type) [Field K] (m : ℕ) : TriNear K m m := by
  classical
  refine ⟨fun e => {(e 0, 0), (e 1, 1)},
    fun e w => if w.2 = 2 then 0 else if w.1 = e w.2 then 1 else 0,
    fun e j => if e 2 = j then 1 else 0,
    fun j w => if w.1 = j ∧ w.2 = 2 then 1 else 0, ?_, ?_, ?_⟩
  · intro e
    exact (Finset.card_insert_le _ _).trans (by simp)
  · rintro e ⟨i,p⟩ h
    fin_cases p <;> simp_all
  · rintro e ⟨i,p⟩
    fin_cases p <;> simp [ite_mul]
```
