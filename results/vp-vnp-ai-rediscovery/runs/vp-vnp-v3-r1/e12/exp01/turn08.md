```lean
namespace Ascent
noncomputable section

inductive Op (V L : Type) (t : ℕ) where
  | var (v : V)
  | lit (c : L)
  | add (i j : Fin t)
  | mul (i j : Fin t)

def Op.denote {V L : Type} [Field L] {t : ℕ}
    (q : ℕ → MvPolynomial V L) : Op V L t → MvPolynomial V L
  | .var v => X v
  | .lit c => C c
  | .add i j => q i + q j
  | .mul i j => q i * q j

theorem encode {V L : Type} [Field L] {p : MvPolynomial V L} {s : ℕ}
    (hp : Computes p s) :
    ∃ (q : ℕ → MvPolynomial V L) (op : (t : ℕ) → Op V L t),
      (∀ t < s, q t = (op t).denote q) ∧ ∃ k < s, q k = p := by
  classical
  obtain ⟨q, hq, hout⟩ := hp
  have hex (t : ℕ) : ∃ o : Op V L t, t < s → q t = o.denote q := by
    by_cases h : t < s
    · rcases hq t h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
      · exact ⟨.var v, fun _ => hv⟩
      · exact ⟨.lit c, fun _ => hc⟩
      · exact ⟨.add ⟨i, hi⟩ ⟨j, hj⟩, fun _ => ha⟩
      · exact ⟨.mul ⟨i, hi⟩ ⟨j, hj⟩, fun _ => hm⟩
    · exact ⟨.lit 0, fun ht => (h ht).elim⟩
  exact ⟨q, fun t => (hex t).choose, fun t => (hex t).choose_spec, hout⟩

variable {V W K L : Type} [Field K]

def row {t : ℕ} (z : W) (x : V → W) (o : Op V L t)
    (u : Fin t → ℕ → MvPolynomial W K) : ℕ → MvPolynomial W K
  | 0 => X z
  | j+1 => match o with
    | .var v => if j = 0 then X (x v) else 0
    | .lit _ => 0
    | .add i k => u i (j+1) + u k (j+1)
    | .mul i k => ∑ a ∈ Finset.range (j+2), u i a * u k (j+1-a)

def piece (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t : ℕ) : ℕ → MvPolynomial W K :=
  row (z t) x (op t) (fun i => piece z x op i.val)
termination_by t
decreasing_by exact i.isLt

theorem split_bound {a b j i k t : ℕ} (hab : a+b = j)
    (hj : 0 < j) (hi : i < t) (hk : k < t) :
    max 1 (a*(i+1)) + max 1 (b*(k+1)) ≤ j*(t+1) := by
  have h₁ := Nat.mul_le_mul_left a (show i+1 ≤ t by omega)
  have h₂ := Nat.mul_le_mul_left b (show k+1 ≤ t by omega)
  have h₃ : 2 ≤ j*(t+1) := calc
    2 = 1*2 := rfl
    _ ≤ _ := Nat.mul_le_mul hj (by omega)
  have h₄ : j*(t+1) = a*t + b*t + j := by
    rw [Nat.mul_add, Nat.mul_one, ← hab, Nat.add_mul]
  simp only [max_def]
  split_ifs <;> omega

theorem degree_sum_le {ι : Type} (S : Finset ι) (f : ι → MvPolynomial W K)
    (B : ℕ) (h : ∀ a ∈ S, (f a).totalDegree ≤ B) :
    (∑ a ∈ S, f a).totalDegree ≤ B :=
  (totalDegree_finsetSum S f).trans (Finset.sup_le h)

theorem piece_degree (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (t j : ℕ) :
    (piece (K := K) z x op t j).totalDegree ≤ max 1 (j*(t+1)) := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    rw [piece]
    cases j with
    | zero => simp [row]
    | succ j =>
      have hb (i : Fin t) :
          max 1 ((j+1)*(i.val+1)) ≤ max 1 ((j+1)*(t+1)) :=
        max_le_max_left _ (Nat.mul_le_mul_left _ (by have := i.isLt; omega))
      cases ho : op t with
      | var v =>
        by_cases hj : j = 0 <;> simp [row, hj]
      | lit c => simp [row]
      | add i k =>
        exact (totalDegree_add _ _).trans (max_le
          ((ih i i.isLt _).trans (hb i)) ((ih k k.isLt _).trans (hb k)))
      | mul i k =>
        apply degree_sum_le
        intro a ha
        have ha' := Finset.mem_range.mp ha
        exact (totalDegree_mul _ _).trans <| (Nat.add_le_add
          (ih i i.isLt _) (ih k k.isLt _)).trans <|
          (split_bound (show a+(j+1-a) = j+1 by omega)
            (by omega) i.isLt k.isLt).trans (le_max_right _ _)

variable [Field L]

def stretch : MvPolynomial V L →+* Polynomial (MvPolynomial V L) :=
  eval₂Hom (Polynomial.C.comp (MvPolynomial.C : L →+* MvPolynomial V L))
    (fun v => Polynomial.C (X v) * Polynomial.X)

theorem stretch_coeff_zero (p : MvPolynomial V L) :
    (stretch p).coeff 0 = C (constantCoeff p) := by
  have h : Polynomial.constantCoeff.comp (stretch (V := V) (L := L)) =
      MvPolynomial.C.comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem stretch_eval_one (p : MvPolynomial V L) :
    Polynomial.eval 1 (stretch p) = p := by
  have h : (Polynomial.evalRingHom 1).comp (stretch (V := V) (L := L)) =
      RingHom.id _ := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [stretch]
  exact DFunLike.congr_fun h p

theorem piece_spec
    (z : ℕ → W) (x : V → W) (op : (t : ℕ) → Op V L t)
    (q : ℕ → MvPolynomial V L) (s : ℕ)
    (hq : ∀ t < s, q t = (op t).denote q)
    (ψ : MvPolynomial W K →+* MvPolynomial V L)
    (hz : ∀ t < s, ψ (X (z t)) = C (constantCoeff (q t)))
    (hx : ∀ v, ψ (X (x v)) = X v)
    (t j : ℕ) (ht : t < s) :
    ψ (piece z x op t j) = (stretch (q t)).coeff j := by
  induction t using Nat.strong_induction_on generalizing j with
  | ind t ih =>
    rw [piece]
    cases j with
    | zero => exact (hz t ht).trans (stretch_coeff_zero _).symm
    | succ j =>
      have aux (i : Fin t) (b : ℕ) :
          ψ (piece z x op i.val b) = (stretch (q i)).coeff b := by
        apply ih i i.isLt
        exact lt_trans i.isLt ht
      have he := hq t ht
      cases ho : op t with
      | var v =>
        rw [ho] at he
        change q t = X v at he
        by_cases hj : j = 0 <;> simp [row, he, stretch, hx, hj, Polynomial.coeff_C]
      | lit c =>
        rw [ho] at he
        change q t = C c at he
        simp [row, he, stretch]
      | add i k =>
        rw [ho] at he
        change q t = q i + q k at he
        simp [row, he, aux]
      | mul i k =>
        rw [ho] at he
        change q t = q i * q k at he
        simp only [row, map_sum, map_mul, aux, he, Polynomial.coeff_mul]
        exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => (stretch (q i)).coeff a * (stretch (q k)).coeff b) (j+1)).symm

theorem stretch_natDegree (p : MvPolynomial V L) :
    (stretch p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  rw [stretch, eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  simp only [RingHom.comp_apply, Polynomial.natDegree_C, zero_add]
  change (∏ v ∈ d.support, (Polynomial.C (X v : MvPolynomial V L) * Polynomial.X) ^ d v).natDegree ≤ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ v ∈ d.support, d v := by
      apply Finset.sum_le_sum
      intro v _
      apply Polynomial.natDegree_pow_le.trans
      have h : (Polynomial.C (X v : MvPolynomial V L) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d v) h
    _ ≤ p.totalDegree := le_totalDegree hd

theorem reconstruct (p : MvPolynomial V L) (d : ℕ) (hd : p.totalDegree ≤ d) :
    ∑ j ∈ Finset.range (d+1), (stretch p).coeff j = p := by
  have hn := (stretch_natDegree p).trans hd
  calc
    _ = ∑ j ∈ Finset.range ((stretch p).natDegree+1), (stretch p).coeff j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))
      intro j _ hj
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      simp only [Finset.mem_range] at hj
      omega
    _ = p := by simpa [Polynomial.eval_eq_sum_range] using stretch_eval_one p

def slotCost (d : ℕ) := 1+(d+1)*2
def tapeCost (s d : ℕ) := s*((d+1)*slotCost d) + (1+(d+1))

variable [Algebra K L] {s r : ℕ}

def specializeFull (θ : Fin s → L) :
    MvPolynomial ((V ⊕ Fin s) ⊕ Fin r) K →+* MvPolynomial (V ⊕ Fin r) L :=
  eval₂Hom (C.comp (algebraMap K L))
    (Sum.elim (Sum.elim (fun v => X (.inl v)) (fun i => C (θ i))) (fun b => X (.inr b)))

theorem lift_instance_of_pieces
    (p : MvPolynomial (V ⊕ Fin r) L) (d : ℕ) (hd : p.totalDegree ≤ d)
    (hp : Computes p s)
    (circ : ∀ (z : ℕ → (V ⊕ Fin s) ⊕ Fin r)
      (x : V ⊕ Fin r → (V ⊕ Fin s) ⊕ Fin r)
      (op : (t : ℕ) → Op (V ⊕ Fin r) L t) (k : ℕ), k < s →
        ∃ m ≤ tapeCost s d, Computes
          (∑ j ∈ Finset.range (d+1), piece (K := K) z x op k j) m) :
    ∃ (θ : Fin s → L) (G : MvPolynomial ((V ⊕ Fin s) ⊕ Fin r) K),
      specializeFull θ G = p ∧ G.totalDegree ≤ max 1 (d*s) ∧
        ∃ m ≤ tapeCost s d, Computes G m := by
  classical
  obtain ⟨q, op, hq, k, hk, hout⟩ := encode hp
  let θ (i : Fin s) := constantCoeff (q i)
  let z (t : ℕ) : (V ⊕ Fin s) ⊕ Fin r :=
    .inl (.inr (if h : t < s then ⟨t, h⟩ else ⟨k, hk⟩))
  let x : V ⊕ Fin r → (V ⊕ Fin s) ⊕ Fin r :=
    Sum.elim (fun v => .inl (.inl v)) Sum.inr
  let ψ := specializeFull (K := K) (V := V) (r := r) θ
  have hz (t : ℕ) (ht : t < s) : ψ (X (z t)) = C (constantCoeff (q t)) := by
    simp [ψ, z, ht, specializeFull, θ]
  have hx (v : V ⊕ Fin r) : ψ (X (x v)) = X v := by
    cases v <;> simp [ψ, x, specializeFull]
  refine ⟨θ, ∑ j ∈ Finset.range (d+1), piece z x op k j, ?_, ?_, circ z x op k hk⟩
  · rw [map_sum]
    calc
      _ = ∑ j ∈ Finset.range (d+1), (stretch (q k)).coeff j :=
        Finset.sum_congr rfl fun j _ => piece_spec z x op q s hq ψ hz hx k j hk
      _ = p := by rw [hout]; exact reconstruct p d hd
  · apply degree_sum_le
    intro j hj
    have hj' := Finset.mem_range.mp hj
    exact (piece_degree z x op k j).trans
      (max_le_max_left 1 (Nat.mul_le_mul (by omega) hk))

theorem budget_envelope (m : ℕ) :
    m+m ≤ 8*(m+1)^3 ∧ max 1 (m*m) ≤ 8*(m+1)^3 ∧ tapeCost m m ≤ 8*(m+1)^3 := by
  refine ⟨?_, max_le ?_ ?_, ?_⟩ <;> simp only [tapeCost, slotCost] <;> ring_nf <;> omega

theorem succ_le_two_pow (a : ℕ) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

theorem polynomial_envelope (a c k : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^A+A := by
  let A := c*(a+2)^k + (c+(a+1)*k)
  refine ⟨A, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · have hb (b : ℕ) : b+1 ≤ n^b :=
      (succ_le_two_pow b).trans (Nat.pow_le_pow_left hn b)
    have hm : n^a+a+1 ≤ n^(a+1) := calc
      _ ≤ n^a*2 := by have := hb a; omega
      _ ≤ n^a*n := Nat.mul_le_mul_left _ hn
      _ = _ := (pow_succ n a).symm
    have hc : c ≤ n^c := by have := hb c; omega
    calc
      _ ≤ n^c*(n^(a+1))^k := Nat.mul_le_mul hc (Nat.pow_le_pow_left hm k)
      _ = n^(c+(a+1)*k) := by rw [pow_add n c, pow_mul n (a+1) k]
      _ ≤ n^A := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
      _ ≤ _ := Nat.le_add_right _ _
  · have hsmall : n^a ≤ 1 := by
      simpa using Nat.pow_le_pow_left (show n ≤ 1 by omega) a
    calc
      _ ≤ c*(a+2)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ A := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_left _ _

end
end Ascent
```
