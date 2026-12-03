```lean
structure GateVerifier (F : Type) [CommSemiring F] where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  poly : MvPolynomial (vars ⊕ Fin bits) F

attribute [instance] GateVerifier.fin

noncomputable def GateVerifier.output {F : Type} [CommSemiring F] (v : GateVerifier F) :
    MvPolynomial v.vars F :=
  ∑ e : Fin v.bits → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0) v.poly

def GateVerifier.Fits {F : Type} [CommSemiring F] (v : GateVerifier F) (s : ℕ) : Prop :=
  Fintype.card v.vars + v.bits ≤ s ∧ v.poly.totalDegree ≤ s ∧ Computes v.poly s

def GateVerifier.OutputFits {F : Type} [CommSemiring F] (v : GateVerifier F) (s : ℕ) : Prop :=
  v.output.totalDegree ≤ s ∧ Computes v.output s

private theorem gv_computes_mono {F V : Type} [CommSemiring F]
    {p : MvPolynomial V F} {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let m : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨m, ?_, k, lt_of_lt_of_le hk hst, by simpa [m, hk] using hout⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨j, hj, u, hu, he⟩ | ⟨j, hj, u, hu, he⟩
    · exact Or.inl ⟨v, by simpa [m, hi] using hv⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [m, hi] using hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, u, hu,
        by simpa [m, hi, hj.trans hi, hu.trans hi] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, hj, u, hu,
        by simpa [m, hi, hj.trans hi, hu.trans hi] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [m, hi]⟩)

private theorem gv_fits_mono {F : Type} [CommSemiring F] {v : GateVerifier F}
    {s t : ℕ} (hv : v.Fits s) (h : s ≤ t) : v.Fits t :=
  ⟨hv.1.trans h, hv.2.1.trans h, gv_computes_mono hv.2.2 h⟩

private theorem gv_output_mono {F : Type} [CommSemiring F] {v : GateVerifier F}
    {s t : ℕ} (hv : v.OutputFits s) (h : s ≤ t) : v.OutputFits t :=
  ⟨hv.1.trans h, gv_computes_mono hv.2 h⟩

private theorem gv_bound_mono (n : ℕ) {a b : ℕ} (h : a ≤ b) :
    n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all <;> omega
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (Nat.succ_pos n) h) h

private theorem gv_comp_bound (a b : ℕ) :
    ∃ c : ℕ, a ≤ c ∧ ∀ n : ℕ, (n ^ a + a) ^ b + b ≤ n ^ c + c := by
  let m := a + 2
  let c := (m ^ a + a) ^ b + b + (a + 2) * b + a
  refine ⟨c, by dsimp [c]; omega, ?_⟩
  intro n
  by_cases hn : n ≤ m
  · have h₁ := Nat.pow_le_pow_left hn a
    have h₂ := Nat.pow_le_pow_left (Nat.add_le_add_right h₁ a) b
    dsimp [c]
    omega
  · have hn₂ : 2 ≤ n := by dsimp [m] at hn; omega
    have han : a ≤ n := by dsimp [m] at hn; omega
    have hp : 0 < n := by omega
    have h₁ : n ^ a ≤ n ^ (a + 1) := Nat.pow_le_pow_right hp (by omega)
    have h₂ : n ≤ n ^ (a + 1) := by
      calc
        n = n ^ 1 := (pow_one n).symm
        _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
    have h₃ : n ^ a + a ≤ n ^ (a + 2) := by
      calc
        n ^ a + a ≤ n ^ (a + 1) + n ^ (a + 1) :=
          Nat.add_le_add h₁ (han.trans h₂)
        _ = n ^ (a + 1) * 2 := by omega
        _ ≤ n ^ (a + 1) * n := Nat.mul_le_mul_left _ hn₂
        _ = n ^ (a + 2) := (pow_succ n (a + 1)).symm
    have h₄ : (n ^ a + a) ^ b ≤ n ^ ((a + 2) * b) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left h₃ b
    have h₅ : (a + 2) * b ≤ c := by dsimp [c]; omega
    have h₆ : b ≤ c := by dsimp [c]; omega
    exact Nat.add_le_add (h₄.trans (Nat.pow_le_pow_right hp h₅)) h₆

/-- Collapse is equivalent to one polynomial bound for all individual verifiers.
In particular, to separate the classes it suffices to refute each exponent with a
finite instance; the instances need not be supplied as a compatible family. -/
theorem vp_eq_vnp_iff_uniform_verifier_bound (F : Type) [CommSemiring F] :
    VP F = VNP F ↔ ∃ b : ℕ, ∀ (s : ℕ) (v : GateVerifier F),
      v.Fits s → v.OutputFits (s ^ b + b) := by
  classical
  constructor
  · intro hEq
    let Bad (n k : ℕ) : Prop := ∃ v : GateVerifier F,
      v.Fits (n + 1) ∧ ¬ v.OutputFits (n ^ k + k)
    let K (n : ℕ) := (Finset.range (n + 1)).filter (Bad n)
    -- At index n choose a verifier defeating the largest attainable exponent ≤ n.
    have exv (n : ℕ) : ∃ v : GateVerifier F, v.Fits (n + 1) ∧
        ∀ k ≤ n, Bad n k → ¬ v.OutputFits (n ^ k + k) := by
      by_cases hne : (K n).Nonempty
      · let m := (K n).max' hne
        have hm : m ∈ K n := Finset.max'_mem _ _
        have hbad : Bad n m := (Finset.mem_filter.mp hm).2
        obtain ⟨v, hv, hfail⟩ := hbad
        refine ⟨v, hv, ?_⟩
        intro k hk hbk hsmall
        have hk' : k ∈ K n :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbk⟩
        have hkm : k ≤ m := Finset.le_max' _ _ hk'
        exact hfail (gv_output_mono hsmall (gv_bound_mono n hkm))
      · let z : GateVerifier F := { vars := Fin 0, bits := 0, poly := 0 }
        refine ⟨z, ?_, ?_⟩
        · refine ⟨by simp [z], by simp [z], ?_⟩
          refine ⟨fun _ => 0, ?_, 0, Nat.zero_lt_succ n, rfl⟩
          intro i _
          exact Or.inr (Or.inl ⟨0, by simp⟩)
        · intro k hk hbk
          have hk' : k ∈ K n :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbk⟩
          exact (hne ⟨k, hk'⟩).elim
    choose v hfit hworst using exv
    let f : Family F := { vars := fun n => (v n).vars, poly := fun n => (v n).output }
    have hf : f ∈ VNP F := by
      refine ⟨fun n => (v n).bits, fun n => (v n).poly, ⟨1, ?_⟩, fun n => rfl⟩
      intro n
      change Fintype.card ((v n).vars ⊕ Fin (v n).bits) ≤ n ^ 1 + 1 ∧
        (v n).poly.totalDegree ≤ n ^ 1 + 1 ∧ Computes (v n).poly (n ^ 1 + 1)
      simpa [GateVerifier.Fits] using hfit n
    rw [← hEq] at hf
    obtain ⟨a, ha⟩ := hf
    have hgood (n : ℕ) (han : a ≤ n) : ¬ Bad n a := by
      intro hb
      exact hworst n a han hb (ha n).2
    refine ⟨a ^ a + a, ?_⟩
    intro s w hw
    let n := max a s
    have hsn : s ≤ n := le_max_right _ _
    have han : a ≤ n := le_max_left _ _
    have hout : w.OutputFits (n ^ a + a) :=
      Classical.byContradiction fun h => hgood n han ⟨w, gv_fits_mono hw (by omega), h⟩
    apply gv_output_mono hout
    by_cases h : a ≤ s
    · simpa only [n, max_eq_right h] using
        (gv_bound_mono s (show a ≤ a ^ a + a by omega))
    · have hsa : s ≤ a := by omega
      simp only [n, max_eq_left hsa]
      omega
  · rintro ⟨b, hb⟩
    apply Set.Subset.antisymm (vp_subset_vnp F)
    intro f hf
    obtain ⟨r, g, ⟨a, ha⟩, he⟩ := hf
    obtain ⟨c, hac, hc⟩ := gv_comp_bound a b
    refine ⟨c, fun n => ?_⟩
    let v : GateVerifier F := { vars := f.vars n, bits := r n, poly := g n }
    obtain ⟨hcard, hdeg, hcirc⟩ := ha n
    change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ n ^ a + a at hcard
    have hcard' : Fintype.card (f.vars n) + r n ≤ n ^ a + a := by simpa using hcard
    have hfit : v.Fits (n ^ a + a) := ⟨hcard', hdeg, hcirc⟩
    have hout := gv_output_mono (hb _ v hfit) (hc n)
    have hid := gv_bound_mono n hac
    have he' : f.poly n = v.output := he n
    rw [he']
    exact ⟨by omega, hout⟩
```
