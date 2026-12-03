```lean
namespace ModuleCertificate

abbrev Cell {V Q : Type} (p : V → Q) (i : Q) := {x : V // p x = i}

def column {T : Type} [Fintype T] (A : T → T → ℤ) (y : T → ℕ) (z : T) : ℤ :=
  ∑ x, (y x : ℤ) * A x z

def Certificate {T : Type} [Fintype T] (A : T → T → ℤ) (y : T → ℕ) : Prop :=
  (∃ x, 0 < y x) ∧ ∀ z, column A y z ≤ 0

-- For neighborhood matrices, the three block identities are coeff_self,
-- coeff_cross, and coeff_fiber from the module reduction.
theorem glue_certificates {V Q : Type} [Fintype V] [Fintype Q] [DecidableEq Q]
    (p : V → Q) (A : V → V → ℤ) (B : Q → Q → ℤ)
    (diag : ∀ i, B i i = 0)
    (cross : ∀ x z, p x ≠ p z → A x z = B (p x) (p z))
    (quotCert : ∃ y, Certificate B y)
    (fiberCert : ∀ i, ∃ b, Certificate (fun x z : Cell p i => A x.val z.val) b) :
    ∃ Y, Certificate A Y := by
  classical
  obtain ⟨y, hy⟩ := quotCert
  choose b hb using fiberCert
  let u (x : V) := b (p x) ⟨x, rfl⟩
  have hu (i : Q) :
      Certificate (fun x z : Cell p i => A x.val z.val) (fun x => u x.val) := by
    have e : (fun x : Cell p i => u x.val) = b i := by
      funext x
      obtain ⟨x, hx⟩ := x
      subst i
      rfl
    rw [e]
    exact hb i
  let m (i : Q) := ∑ x : Cell p i, u x.val
  let L := ∏ i : Q, m i
  let d (i : Q) := (Finset.univ.erase i).prod m
  let c (i : Q) := d i * y i
  let Y (x : V) := c (p x) * u x
  have mpos (i : Q) : 0 < m i := by
    obtain ⟨x, hx⟩ := (hu i).1
    exact lt_of_lt_of_le hx (Finset.single_le_sum
      (fun (z : Cell p i) _ => Nat.zero_le (u z.val)) (Finset.mem_univ x))
  have dpos (i : Q) : 0 < d i := Finset.prod_pos fun j _ => mpos j
  have dm (i : Q) : d i * m i = L := by
    change (Finset.univ.erase i).prod m * m i = Finset.univ.prod m
    calc
      _ = (insert i (Finset.univ.erase i)).prod m := by
        rw [Finset.prod_insert (by simp : i ∉ (Finset.univ : Finset Q).erase i), mul_comm]
      _ = _ := by rw [Finset.insert_erase (Finset.mem_univ i)]
  have total (i : Q) : (∑ x : Cell p i, Y x.val) = L * y i := by
    calc
      _ = ∑ x : Cell p i, c i * u x.val :=
        Finset.sum_congr rfl fun x _ => by simp only [Y, x.property]
      _ = c i * m i := (Finset.mul_sum ..).symm
      _ = (d i * m i) * y i := by dsimp only [c]; ac_rfl
      _ = _ := by rw [dm]
  refine ⟨Y, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hy.1
    obtain ⟨x, hx⟩ := (hu i).1
    refine ⟨x.val, ?_⟩
    simpa only [Y, x.property, c] using Nat.mul_pos (Nat.mul_pos (dpos i) hi) hx
  · intro z
    have cellBound (i : Q) :
        (∑ x : Cell p i, (Y x.val : ℤ) * A x.val z) ≤
          (L : ℤ) * (y i : ℤ) * B i (p z) := by
      by_cases h : i = p z
      · subst i
        let t : Cell p (p z) := ⟨z, rfl⟩
        rw [diag, mul_zero]
        calc
          _ = (c (p z) : ℤ) *
              column (fun x v : Cell p (p z) => A x.val v.val) (fun x => u x.val) t := by
            rw [column, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro x _
            simp only [Y, x.property, Nat.cast_mul, mul_assoc, t]
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) ((hu (p z)).2 t)
      · apply le_of_eq
        calc
          _ = (∑ x : Cell p i, (Y x.val : ℤ)) * B i (p z) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            have hn : p x.val ≠ p z := fun e => h (x.property.symm.trans e)
            rw [cross x.val z hn, x.property]
          _ = _ := by rw [← Nat.cast_sum, total i, Nat.cast_mul]
    let e := Equiv.sigmaFiberEquiv p
    calc
      column A Y z = ∑ x : Sigma (Cell p), (Y (e x) : ℤ) * A (e x) z :=
        (e.sum_comp (fun v => (Y v : ℤ) * A v z)).symm
      _ = ∑ i : Q, ∑ x : Cell p i, (Y x.val : ℤ) * A x.val z :=
        Fintype.sum_sigma _
      _ ≤ ∑ i : Q, (L : ℤ) * (y i : ℤ) * B i (p z) :=
        Finset.sum_le_sum fun i _ => cellBound i
      _ = (L : ℤ) * column B y (p z) := by simp only [column, Finset.mul_sum, mul_assoc]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (hy.2 (p z))

end ModuleCertificate
```
