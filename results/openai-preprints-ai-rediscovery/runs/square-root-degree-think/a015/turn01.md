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
      simpa only [gate, Equiv.apply_symm_apply] using
        h (e.symm ((i,j),(s,t)))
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

private theorem score {n : ℕ} {R C : Type*} [Fintype R] [Fintype C]
    (e : Cube (Fin n) ≃ Chart R C) (a b : R → C → ℤ)
    (u : R → ℤ) (v : C → ℤ) :
    singletonSum (gate e a b u v) = singletonSum (gate e a b 0 0) +
      (∑ i, (u i : ℝ) * singletonSum (rowAtom e i)) +
      (∑ j, (v j : ℝ) * singletonSum (colAtom e j)) := by
  classical
  have exch {I : Type*} [Fintype I] (c : I → ℤ) (g : I → Cube (Fin n) → ℝ) :
      (∑ k : Fin n, ∑ i, (c i : ℝ) * fourierCoeff (g i) {k}) =
      ∑ i, (c i : ℝ) * singletonSum (g i) := by
    rw [Finset.sum_comm]
    simp only [singletonSum, Finset.mul_sum]
  change (∑ k : Fin n, fourierCoeff (gate e a b u v) {k}) = _
  simp_rw [spectrum e a b u v]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    exch u (rowAtom e), exch v (colAtom e)]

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

/-- For a fixed mixed table on two antipodal block charts, test just two explicit
repairs, rather than searching over all integer-valued pure-block corrections.
No degree bound on the unrepaired mixed table is assumed. -/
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
      exact add_le_add (add_le_add_left (Finset.sum_le_sum (fun i _ => (ur i).2.2)) _)
        (Finset.sum_le_sum (fun j _ => (vc j).2.2))
  · rintro ⟨p,_,h⟩
    exact ⟨_,_,h⟩

end TwoBlockRepair
```
