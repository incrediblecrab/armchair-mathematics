```lean
namespace LineFamilyDescent

variable {F E V : Type} [Field F] [Field E] [Algebra F E]

/-- The gate bound from the coefficient-table construction, expanded so that
this block can be checked independently of the preceding submission. -/
def cost (s d : ℕ) : ℕ :=
  let B := s*d+1
  let N := (d+1)*(B+1)
  s*(N*(1+(d+1)*(2+(B+1)*2))) + (1+N*3)

theorem cost_bound (m : ℕ) :
    m ≤ (m+2)^8 ∧ cost m m ≤ (m+2)^8 := by
  constructor
  · ring_nf <;> omega
  · dsimp [cost]
    ring_nf <;> omega

theorem pow_dom (n : ℕ) (hn : 2 ≤ n) (k : ℕ) : k+1 ≤ n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc
      k+1+1 ≤ (k+1)*2 := by omega
      _ ≤ n^k*n := Nat.mul_le_mul ih hn

theorem budget_exponent (a : ℕ) :
    ∃ w : ℕ, ∀ n : ℕ,
      n^a+a ≤ n^w+w ∧ cost (n^a+a) (n^a+a) ≤ n^w+w := by
  let w := (a+2)*8 + (a+3)^8
  refine ⟨w, fun n => ?_⟩
  let m := n^a+a
  have hm : (m+2)^8 ≤ n^w+w := by
    by_cases hn : 2 ≤ n
    · have hna := pow_dom n hn a
      have hb : m+2 ≤ n^(a+2) := by
        calc
          m+2 ≤ n^a*(2*2) := by dsimp [m]; omega
          _ ≤ n^a*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn)
          _ = n^(a+2) := by rw [pow_add, pow_two]
      calc
        (m+2)^8 ≤ (n^(a+2))^8 := Nat.pow_le_pow_left hb _
        _ = n^((a+2)*8) := (pow_mul n (a+2) 8).symm
        _ ≤ n^w := by
          have hp : 1 ≤ n^((a+3)^8) := Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) _)
          simpa only [w, pow_add, mul_one] using Nat.mul_le_mul_left (n^((a+2)*8)) hp
        _ ≤ n^w+w := by omega
    · have hn' : n ≤ 1 := by omega
      have hna : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left hn' a
      have hb : m+2 ≤ a+3 := by dsimp [m]; omega
      exact (Nat.pow_le_pow_left hb 8).trans (by dsimp [w]; omega)
  exact ⟨(cost_bound m).1.trans hm, (cost_bound m).2.trans hm⟩

theorem pad {p : MvPolynomial V F} {s t : ℕ} (h : Computes p s) (hst : s ≤ t) :
    Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let L (i : ℕ) := if i < s then l i else (C 0 : MvPolynomial V F)
  have keep (i : ℕ) (hi : i < s) : L i = l i := if_pos hi
  refine ⟨L, ?_, o, ho.trans_le hst, (keep o ho).trans hout⟩
  intro k _
  by_cases hk : k < s
  · rw [keep k hk]
    rcases hl k hk with hv | hc | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa only [keep i (hi.trans hk), keep j (hj.trans hk)] using ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa only [keep i (hi.trans hk), keep j (hj.trans hk)] using hm⟩))
  · exact Or.inr (Or.inl ⟨0, if_neg hk⟩)

def LineCircuit (α : E) (p : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V E,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ c : E, l k = C c) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    (∃ o < s, l o = MvPolynomial.map (algebraMap F E) p) ∧
    ∀ i < s, ∃ a b : F,
      constantCoeff (l i) = algebraMap F E a + algebraMap F E b * α

def LineFamily (K : Type) [Field K] [Algebra F K] (f : Family F) : Prop :=
  ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n^a+a ∧ (f.poly n).totalDegree ≤ n^a+a ∧
    ∃ α : K, LineCircuit α (f.poly n) (n^a+a)

theorem map_line_zero (p : MvPolynomial V F) {s : ℕ} (h : Computes p s) :
    LineCircuit (0 : E) p s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let M := MvPolynomial.map (algebraMap F E) (σ := V)
  refine ⟨fun i => M (l i), ?_, ⟨k, hk, congrArg M hout⟩, ?_⟩
  · intro j hj
    rcases hl j hj with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨i, hi, k', hk', h'⟩ | ⟨i, hi, k', hk', h'⟩
    · exact Or.inl ⟨v, by simp [M, hv]⟩
    · exact Or.inr (Or.inl ⟨algebraMap F E a, by simp [M, ha]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, k', hk', by simp [M, h']⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, k', hk', by simp [M, h']⟩))
  · have hcc (q : MvPolynomial V F) :
        constantCoeff (M q) = algebraMap F E (constantCoeff q) := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [M]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p v _ => simp [M]
    intro i _
    exact ⟨constantCoeff (l i), 0, by simpa only [map_zero, zero_mul, add_zero] using hcc (l i)⟩

/-- The `descend` premise is the pointwise theorem from turn 6: unpack
`LineCircuit` and apply `DescBuild.computes_descend_lowSpan`. The two
expressions for the budget are definitionally equal. -/
theorem vp_iff_lineFamily_of_pointwise
    (descend : ∀ {W : Type} (α : E) (p : MvPolynomial W F) (s d : ℕ),
      p.totalDegree ≤ d → LineCircuit α p s → Computes p (cost s d))
    (f : Family F) : f ∈ VP F ↔ LineFamily E f := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hc⟩ := ha n
    exact ⟨hv, hd, 0, map_line_zero _ hc⟩
  · rintro ⟨a, ha⟩
    obtain ⟨w, hw⟩ := budget_exponent a
    refine ⟨w, fun n => ?_⟩
    obtain ⟨hv, hd, α, hc⟩ := ha n
    exact ⟨hv.trans (hw n).1, hd.trans (hw n).1,
      pad (descend α (f.poly n) _ _ hd hc) (hw n).2⟩

end LineFamilyDescent
```
