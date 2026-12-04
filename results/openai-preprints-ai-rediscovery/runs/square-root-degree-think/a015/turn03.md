```lean
namespace TwoBlockRepair

abbrev Chart (R C : Type*) := (R × C) × (Bool × Bool)

private def entry (a b : ℤ) (s t : Bool) : ℤ :=
  if s then -(if t then a + b else a - b)
  else if t then a - b else a + b

private def chartVal {R C : Type*} (a b : R → C → ℤ)
    (u : R → ℤ) (v : C → ℤ) (y : Chart R C) : ℤ :=
  entry (a y.1.1 y.1.2 + u y.1.1) (b y.1.1 y.1.2 + v y.1.2) y.2.1 y.2.2

noncomputable def gate {n : ℕ} {R C : Type*} (e : Cube (Fin n) ≃ Chart R C)
    (a b : R → C → ℤ) (u : R → ℤ) (v : C → ℤ) (x : Cube (Fin n)) : ℝ :=
  (chartVal a b u v (e x) : ℝ)

private def unitZ (k : ℤ) : Prop := k = -1 ∨ k = 1

private theorem gate_boolean {n : ℕ} {R C : Type*} (e : Cube (Fin n) ≃ Chart R C)
    (a b : R → C → ℤ) (u : R → ℤ) (v : C → ℤ) :
    IsBoolean (gate e a b u v) ↔ ∀ i j,
      unitZ ((a i j + u i) + (b i j + v j)) ∧
      unitZ ((a i j + u i) - (b i j + v j)) := by
  have castOK (k : ℤ) : ((k : ℝ) = -1 ∨ (k : ℝ) = 1) ↔ unitZ k := by
    unfold unitZ
    constructor <;> intro h <;> exact_mod_cast h
  constructor
  · intro h i j
    have test (s t : Bool) : unitZ (chartVal a b u v ((i,j),(s,t))) := by
      apply (castOK _).mp
      simpa only [gate, Equiv.apply_symm_apply] using h (e.symm ((i,j),(s,t)))
    exact ⟨test false false, test false true⟩
  · intro h x
    apply (castOK (chartVal a b u v (e x))).mpr
    rcases e x with ⟨⟨i,j⟩,s,t⟩
    obtain ⟨hp,hm⟩ := h i j
    cases s <;> cases t <;> simp only [chartVal, entry, unitZ, Bool.false_eq_true,
      ↓reduceIte] at * <;> omega

private noncomputable def atom {X I : Type*} (key : X → I) (s : X → Bool)
    (i : I) (x : X) : ℝ := by
  classical
  exact if i = key x then sign (s x) else 0

noncomputable def rowAtom {n : ℕ} {R C : Type*} (e : Cube (Fin n) ≃ Chart R C)
    (i : R) : Cube (Fin n) → ℝ :=
  atom (fun x => (e x).1.1) (fun x => (e x).2.1) i

noncomputable def colAtom {n : ℕ} {R C : Type*} (e : Cube (Fin n) ≃ Chart R C)
    (j : C) : Cube (Fin n) → ℝ :=
  atom (fun x => (e x).1.2) (fun x => (e x).2.2) j

private theorem sum_atoms {X I : Type*} [Fintype I] (key : X → I) (s : X → Bool)
    (w : I → ℤ) (x : X) :
    (∑ i, (w i : ℝ) * atom key s i x) = sign (s x) * (w (key x) : ℝ) := by
  classical
  simp [atom, mul_ite, mul_comm]

private theorem cast_entry (a b : ℤ) (s t : Bool) :
    (entry a b s t : ℝ) = sign s * (a : ℝ) + sign t * (b : ℝ) := by
  cases s <;> cases t <;> simp [entry,sign] <;> ring

theorem gate_balanced {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ) (u : R → ℤ) (v : C → ℤ) :
    average (gate e a b u v) = 0 := by
  classical
  let G (y : Chart R C) : ℝ := (chartVal a b u v y : ℝ)
  have cell (z : R × C) : (∑ w : Bool × Bool, G (z,w)) = 0 := by
    simp [Fintype.sum_prod_type, Fintype.sum_bool, G, chartVal, cast_entry, sign] <;> ring
  have tot : (∑ y : Chart R C, G y) = 0 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun z _ => cell z
  unfold average
  change _ * (∑ x, G (e x)) = 0
  rw [e.sum_comp G, tot, mul_zero]

private theorem coeff_addition {n : ℕ} (f g : Cube (Fin n) → ℝ) (S : Finset (Fin n)) :
    fourierCoeff (fun x => f x + g x) S = fourierCoeff f S + fourierCoeff g S := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average,
    add_mul, Finset.sum_add_distrib, mul_add]

private theorem spectrum {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ)
    (u : R → ℤ) (v : C → ℤ) (S : Finset (Fin n)) :
    fourierCoeff (gate e a b u v) S =
      fourierCoeff (gate e a b 0 0) S +
      (∑ i, (u i : ℝ) * fourierCoeff (rowAtom e i) S) +
      (∑ j, (v j : ℝ) * fourierCoeff (colAtom e j) S) := by
  classical
  have split : gate e a b u v = fun x =>
      (gate e a b 0 0 x + ∑ i, (u i : ℝ) * rowAtom e i x) +
      ∑ j, (v j : ℝ) * colAtom e j x := by
    funext x
    simp only [rowAtom, colAtom, sum_atoms, gate, chartVal, cast_entry,
      Pi.zero_apply, add_zero, Int.cast_add]
    ring
  rw [split]
  simp only [coeff_addition, pack_coeff_sum, pack_coeff_scale]

private theorem score_exchange {n : ℕ} {I : Type*} [Fintype I]
    (c : I → ℤ) (g : I → Cube (Fin n) → ℝ) :
    (∑ k : Fin n, ∑ i, (c i : ℝ) * fourierCoeff (g i) {k}) =
      ∑ i, (c i : ℝ) * singletonSum (g i) := by
  rw [Finset.sum_comm]
  simp only [singletonSum, Finset.mul_sum]

private theorem score {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ)
    (u : R → ℤ) (v : C → ℤ) :
    singletonSum (gate e a b u v) = singletonSum (gate e a b 0 0) +
      (∑ i, (u i : ℝ) * singletonSum (rowAtom e i)) +
      (∑ j, (v j : ℝ) * singletonSum (colAtom e j)) := by
  classical
  change (∑ k : Fin n, fourierCoeff (gate e a b u v) {k}) = _
  simp_rw [spectrum e a b u v]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    score_exchange u (rowAtom e), score_exchange v (colAtom e)]
  simp only [singletonSum]

private theorem degree_test {n d : ℕ} (f : Cube (Fin n) → ℝ) :
    fourierDegree f ≤ d ↔ ∀ S : Finset (Fin n), d < S.card → fourierCoeff f S = 0 := by
  classical
  constructor
  · intro h S hs
    by_contra hn
    have hh : S.card ≤ fourierDegree f :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    omega
  · intro h
    apply Finset.sup_le
    intro S hm
    by_contra! hh
    exact (Finset.mem_filter.mp hm).2 (h S hh)

private noncomputable def peak {I : Type*} [Fintype I] [Nonempty I] (f : I → ℤ) : I :=
  Classical.choose (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)

private theorem le_peak {I : Type*} [Fintype I] [Nonempty I] (f : I → ℤ) (i : I) :
    f i ≤ f (peak f) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)).2
    i (Finset.mem_univ i)

noncomputable def bestShift {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℤ) (p : ℤ) (w : ℝ) : ℤ :=
  if 0 ≤ w then
    let h := 1 - f (peak f)
    h - (h-p)%2
  else
    let l := -1 - f (peak (fun i => -f i))
    l + (p-l)%2

private theorem bestShift_spec {I : Type*} [Fintype I] [Nonempty I]
    (f : I → ℤ) (p k : ℤ) (w : ℝ) (hk : k%2 = p%2)
    (hb : ∀ i, -1 ≤ f i + k ∧ f i + k ≤ 1) :
    (bestShift f p w)%2 = k%2 ∧
    (∀ i, -1 ≤ f i + bestShift f p w ∧ f i + bestShift f p w ≤ 1) ∧
    (k : ℝ)*w ≤ (bestShift f p w : ℝ)*w := by
  by_cases hw : 0 ≤ w
  · let h := 1 - f (peak f)
    have he : bestShift f p w = h - (h-p)%2 := by simp [bestShift,hw,h]
    have hkh : k ≤ h := by
      have := hb (peak f)
      dsimp only [h]
      omega
    have hl : k ≤ h - (h-p)%2 := by omega
    rw [he]
    refine ⟨by omega, ?_, mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hw⟩
    intro i
    have := hb i
    have := le_peak f i
    dsimp only [h] at *
    omega
  · let l := -1 - f (peak (fun i => -f i))
    have he : bestShift f p w = l + (p-l)%2 := by simp [bestShift,hw,l]
    have hlk : l ≤ k := by
      have := hb (peak (fun i => -f i))
      dsimp only [l]
      omega
    have hl : l + (p-l)%2 ≤ k := by omega
    rw [he]
    refine ⟨by omega, ?_, mul_le_mul_of_nonpos_right (by exact_mod_cast hl) (le_of_not_ge hw)⟩
    intro i
    have := hb i
    have hn : -f i ≤ -f (peak (fun j => -f j)) := le_peak (fun j => -f j) i
    dsimp only [l] at *
    omega

private def colResid {R C : Type*} (a b : R → C → ℤ) (i₀ : R) (p : ℤ) (j : C) : ℤ :=
  1 - a i₀ j - b i₀ j - p

private def rowResid {R C : Type*} (a b : R → C → ℤ) (i₀ : R) (j₀ : C)
    (p : ℤ) (i : R) : ℤ :=
  1 - a i j₀ - b i j₀ - colResid a b i₀ p j₀

noncomputable def rowRepair {n : ℕ} {R C : Type*} [Fintype C] [Nonempty C]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ) (i₀ : R) (j₀ : C)
    (p : ℤ) (i : R) : ℤ :=
  bestShift (a i) (rowResid a b i₀ j₀ p i) (singletonSum (rowAtom e i))

noncomputable def colRepair {n : ℕ} {R C : Type*} [Fintype R] [Nonempty R]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ) (i₀ : R)
    (p : ℤ) (j : C) : ℤ :=
  bestShift (fun i => b i j) (colResid a b i₀ p j) (singletonSum (colAtom e j))

def Passes {n : ℕ} (d : ℕ) (target : ℝ) (f : Cube (Fin n) → ℝ) : Prop :=
  IsBoolean f ∧ fourierDegree f ≤ d ∧ target ≤ singletonSum f

theorem two_candidate_test {n d : ℕ} {R C : Type*}
    [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ) (i₀ : R) (j₀ : C)
    (target : ℝ)
    (hr : ∀ i, fourierDegree (rowAtom e i) ≤ d)
    (hc : ∀ j, fourierDegree (colAtom e j) ≤ d) :
    (∃ u v, Passes d target (gate e a b u v)) ↔
    ∃ p : ℤ, (p = 0 ∨ p = 1) ∧
      Passes d target (gate e a b (rowRepair e a b i₀ j₀ p) (colRepair e a b i₀ p)) := by
  classical
  constructor
  · rintro ⟨u,v,hbool,hdeg,hgain⟩
    have ok := (gate_boolean e a b u v).mp hbool
    let p := u i₀ % 2
    let U := rowRepair e a b i₀ j₀ p
    let V := colRepair e a b i₀ p
    have cp (j : C) : v j % 2 = colResid a b i₀ p j % 2 := by
      have h := (ok i₀ j).1
      unfold unitZ at h
      dsimp only [colResid,p]
      omega
    have rp (i : R) : u i % 2 = rowResid a b i₀ j₀ p i % 2 := by
      have h := (ok i j₀).1
      unfold unitZ at h
      have := cp j₀
      dsimp only [rowResid]
      omega
    have bounds (i : R) (j : C) :
        (-1 ≤ a i j + u i ∧ a i j + u i ≤ 1) ∧
        (-1 ≤ b i j + v j ∧ b i j + v j ≤ 1) := by
      obtain ⟨hp,hm⟩ := ok i j
      unfold unitZ at hp hm
      omega
    have ur (i : R) :
        U i % 2 = u i % 2 ∧
        (∀ j, -1 ≤ a i j + U i ∧ a i j + U i ≤ 1) ∧
        (u i : ℝ)*singletonSum (rowAtom e i) ≤ (U i : ℝ)*singletonSum (rowAtom e i) :=
      bestShift_spec _ _ _ _ (rp i) (fun j => (bounds i j).1)
    have vc (j : C) :
        V j % 2 = v j % 2 ∧
        (∀ i, -1 ≤ b i j + V j ∧ b i j + V j ≤ 1) ∧
        (v j : ℝ)*singletonSum (colAtom e j) ≤ (V j : ℝ)*singletonSum (colAtom e j) :=
      bestShift_spec _ _ _ _ (cp j) (fun i => (bounds i j).2)
    refine ⟨p, by dsimp only [p]; omega, ?_⟩
    change Passes d target (gate e a b U V)
    refine ⟨(gate_boolean e a b U V).mpr ?_, (degree_test _).mpr ?_, ?_⟩
    · intro i j
      have hu := (ur i).1
      have hv := (vc j).1
      have h₁ := (ur i).2.1 j
      have h₂ := (vc j).2.1 i
      have ho := (ok i j).1
      unfold unitZ at ho ⊢
      omega
    · intro S hs
      have r (i : R) := (degree_test _).mp (hr i) S hs
      have c (j : C) := (degree_test _).mp (hc j) S hs
      have old := (degree_test _).mp hdeg S hs
      simpa only [spectrum e a b U V, r, c, mul_zero, Finset.sum_const_zero, add_zero]
        using (show fourierCoeff (gate e a b 0 0) S = 0 by
          simpa only [spectrum e a b u v, r, c, mul_zero, Finset.sum_const_zero,
            add_zero] using old)
    · apply hgain.trans
      rw [score e a b u v, score e a b U V]
      exact add_le_add
        (add_le_add (le_refl _) (Finset.sum_le_sum (fun i _ => (ur i).2.2)))
        (Finset.sum_le_sum (fun j _ => (vc j).2.2))
  · rintro ⟨p,_,h⟩
    exact ⟨_,_,h⟩

end TwoBlockRepair

namespace UnbalancedSix

/-- After dropping rows of nonpositive gain, a width-six packing first reaches
gain 40 with `3*q0 + 2*q1 + q2 = 40`. Use layer seven at arity 24 when
the opposite-pin pair budget is below 300, and layer eight at arity 25 otherwise. -/
theorem surviving_profiles (q0 q1 q2 : ℕ) (hs : 3*q0 + 2*q1 + q2 = 40)
    (ha : 5*q1 + 8*q2 < 300 → 31824*q0 + 18564*q1 + 8568*q2 ≤ 346104)
    (hb : 300 ≤ 5*q1 + 8*q2 → 75582*q0 + 50388*q1 + 27132*q2 ≤ 1081575) :
    (q0 = 0 ∧ q1 = 1 ∧ q2 = 38) ∨ (q0 = 0 ∧ q1 = 2 ∧ q2 = 36) := by
  omega

/-- In the first profile at most 171 layer-eight points are uncovered.
Pin any positive coordinate of the one-minus row to minus. -/
theorem one_minus_profile (holes pinned free : ℕ) (hs : holes ≤ 171)
    (hcount : holes + 27132*pinned + 8568*free = 346104) : False := by
  omega

private theorem bits {α : Type*} (U : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ U, if p x then (1 : ℕ) else 0) = (U.filter p).card := by
  simp [← Finset.sum_filter]

/-- In the second profile the 528 uncovered seven-sets cannot have the
required coordinate marginals. Six coordinates would each occur 511 times;
at least 426 seven-sets would contain all six. -/
theorem two_minus_profile (H : Finset (Finset (Fin 24)))
    (hs : ∀ s ∈ H, s.card = 7) (hm : H.card = 528)
    (hc : ∀ i : Fin 24, ∃ k : ℕ, (H.filter fun s => i ∈ s).card + 476*k = 100947) :
    False := by
  classical
  let d (i : Fin 24) := (H.filter fun s => i ∈ s).card
  let T := Finset.univ.filter fun i : Fin 24 => d i = 511
  have dich (i : Fin 24) : d i = 35 ∨ d i = 511 := by
    obtain ⟨k,hk⟩ := hc i
    change d i + 476*k = 100947 at hk
    have ub : d i ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have layer (s : Finset (Fin 24)) (c : ℕ) :
      (∑ i : Fin 24, if i ∈ s then c else 0) = s.card * c := by
    have he : (Finset.univ.filter fun i : Fin 24 => i ∈ s) = s := by ext; simp
    simp [← Finset.sum_filter, he]
  have sum₁ : (∑ i, d i) = 3696 := calc
    _ = ∑ i : Fin 24, ∑ s ∈ H, if i ∈ s then 1 else 0 := by
      simp only [bits, d]
    _ = ∑ s ∈ H, ∑ i : Fin 24, if i ∈ s then 1 else 0 := Finset.sum_comm
    _ = ∑ _s ∈ H, 7 := Finset.sum_congr rfl fun s hh => by rw [layer, mul_one, hs s hh]
    _ = _ := by simp [hm]
  have decomp (i : Fin 24) : d i = 35 + (if i ∈ T then 476 else 0) := by
    rcases dich i with h | h <;> simp [T,h]
  have sum₂ : (∑ i, d i) = 840 + T.card * 476 := calc
    _ = ∑ i : Fin 24, (35 + (if i ∈ T then 476 else 0)) :=
      Finset.sum_congr rfl fun i _ => decomp i
    _ = _ := by rw [Finset.sum_add_distrib, layer]; norm_num
  have hT : T.card = 6 := by omega
  have miss (i : Fin 24) (hi : i ∈ T) :
      (∑ s ∈ H, if i ∉ s then (1 : ℕ) else 0) = 17 := by
    have he := Finset.sum_congr (s₁ := H) rfl (fun s _ =>
      show (if i ∈ s then 1 else 0) + (if i ∉ s then 1 else 0) = (1 : ℕ) by
        by_cases h : i ∈ s <;> simp [h])
    rw [Finset.sum_add_distrib, bits H (fun s => i ∈ s)] at he
    have hv : d i = 511 := (Finset.mem_filter.mp hi).2
    change d i + _ = _ at he
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hm] at he
    omega
  let K := H.filter fun s => T ⊆ s
  have sub : K ⊆ Finset.univ.image (fun i : Fin 24 => insert i T) := by
    intro s hh
    obtain ⟨hsH,hTs⟩ := Finset.mem_filter.mp hh
    have h7 := hs s hsH
    have hn : ¬s ⊆ T := by
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨i,hsi,hiT⟩ : ∃ i ∈ s, i ∉ T := by
      by_contra! h
      exact hn (fun i hi => h i hi)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hsi
      · exact hTs hj
    · rw [Finset.card_insert_of_notMem hiT, hT, h7]
  have hK : K.card ≤ 24 := calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Fin 24)).card := Finset.card_image_le
    _ = _ := by simp
  have countbad :
      (∑ s ∈ H, ∑ i ∈ T, if i ∉ s then (1 : ℕ) else 0) = 102 := calc
    _ = ∑ i ∈ T, ∑ s ∈ H, if i ∉ s then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _i ∈ T, 17 := Finset.sum_congr rfl miss
    _ = _ := by simp [hT]
  have cover (s : Finset (Fin 24)) :
      1 ≤ (if T ⊆ s then 1 else 0) + ∑ i ∈ T, if i ∉ s then (1 : ℕ) else 0 := by
    by_cases h : T ⊆ s
    · simp [h]
    · obtain ⟨i,hi,his⟩ : ∃ i ∈ T, i ∉ s := by
        by_contra! ha
        exact h (fun j hj => ha j hj)
      simpa [h,his] using
        (Finset.single_le_sum (f := fun j => if j ∉ s then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hi)
  have he := Finset.sum_le_sum (s := H) (fun s _ => cover s)
  rw [Finset.sum_add_distrib, countbad, bits] at he
  have he' : H.card ≤ K.card + 102 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, K] using he
  omega

end UnbalancedSix
```
