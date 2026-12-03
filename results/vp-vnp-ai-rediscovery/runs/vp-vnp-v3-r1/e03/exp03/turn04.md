```lean
namespace RootSplit

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  classical
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let L := fun i => if i < s then l i else 0
  refine ⟨L, ?_, k, hk.trans_le hst, by simpa [L, hk] using hout⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
    · exact Or.inl ⟨v, by simpa [L, hi] using h⟩
    · exact Or.inr (Or.inl ⟨c, by simpa [L, hi] using h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by
        simpa [L, hi, ha.trans hi, hb.trans hi] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by
        simpa [L, hi, ha.trans hi, hb.trans hi] using h⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, hi]⟩)

theorem budget_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all
  | succ n => gcongr

theorem budget_comp (a c : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ^ c + c) ^ a + a ≤ n ^ b + b := by
  let b := (c+1)*a + (c+1)^a + a
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hsmall : n ^ c ≤ 1 := by simpa using Nat.pow_le_pow_left hn c
    calc
      _ ≤ (1+c)^a + a := by gcongr
      _ ≤ b := by dsimp [b]; rw [Nat.add_comm 1 c]; omega
      _ ≤ _ := Nat.le_add_left _ _
  · have htwo : 2 ≤ n := by omega
    have hc : c ≤ n ^ c := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ]
        have hpos : 0 < n ^ c := pow_pos (by omega) _
        nlinarith
    have hbase : n ^ c + c ≤ n ^ (c+1) := by rw [pow_succ]; nlinarith
    have hexp : (c+1)*a ≤ b := by dsimp [b]; omega
    have ha : a ≤ b := by dsimp [b]; omega
    calc
      _ ≤ (n^(c+1))^a + a := by gcongr
      _ = n^((c+1)*a) + a := by rw [pow_mul]
      _ ≤ n^b + b := by gcongr

theorem vp_of_gate_transfer {R : Type} [CommSemiring R] (f g : Family R)
    (k : ℕ → ℕ) (c : ℕ)
    (hbound : ∀ n, k n ≤ n^c+c ∧ Fintype.card (f.vars n) ≤ n^c+c ∧
      (f.poly n).totalDegree ≤ n^c+c)
    (hgate : ∀ n s, Computes (g.poly (k n)) s → Computes (f.poly n) s)
    (hg : g ∈ VP R) : f ∈ VP R := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := budget_comp a c
  refine ⟨max c b, fun n => ?_⟩
  obtain ⟨hk, hv, hd⟩ := hbound n
  have hc := budget_mono n (le_max_left c b)
  refine ⟨hv.trans hc, hd.trans hc, computes_pad (hgate n _ (ha (k n)).2.2) ?_⟩
  calc
    (k n)^a + a ≤ (n^c+c)^a+a := by gcongr
    _ ≤ n^b+b := hb n
    _ ≤ _ := budget_mono n (le_max_right c b)

abbrev I (n : ℕ) := Fin (n + 1)
abbrev E (n : ℕ) := Option (Option (Fin n))

def cycleEdge {n : ℕ} (τ : Equiv.Perm (I n)) : E n → Option (I n) × Option (I n)
  | none => (none, some (τ 0))
  | some none => (some (τ (Fin.last n)), none)
  | some (some i) => (some (τ i.castSucc), some (τ i.succ))

noncomputable def rootedCyclePoly (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (Option (I n) × Option (I n)) R :=
  ∑ τ : Equiv.Perm (I n), ∏ e : E n, X (cycleEdge τ e)

noncomputable def linPath (R : Type) [CommSemiring R] (n : ℕ) :
    MvPolynomial (I n × I n) R :=
  ∑ τ : Equiv.Perm (I n), ∏ i : Fin n, X (τ i.castSucc, τ i.succ)

noncomputable def cycleFam (R : Type) [CommSemiring R] : Family R where
  vars n := Option (I n) × Option (I n)
  poly := rootedCyclePoly R

noncomputable def pathFam (R : Type) [CommSemiring R] : Family R where
  vars n := I n × I n
  poly := linPath R

theorem weight_degree {R V T J : Type} [CommSemiring R] [Nontrivial R]
    [Fintype T] [Fintype J] (edge : T → J → V) :
    (∑ t : T, ∏ j : J, (X (edge t j) : MvPolynomial V R)).totalDegree ≤
      Fintype.card J := by
  classical
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro t _
  exact (totalDegree_finsetProd _ _).trans (by simp)

theorem square_bound (n : ℕ) : (n+2)*(n+2) ≤ n^9+9 := by
  by_cases h : n ≤ 1
  · interval_cases n <;> decide
  · have hn : n+2 ≤ n^2 := by nlinarith
    calc
      _ ≤ n^2 * n^2 := Nat.mul_le_mul hn hn
      _ = n^4 := by ring
      _ ≤ n^9 := by gcongr <;> omega
      _ ≤ _ := Nat.le_add_right _ _

theorem family_equivalence_of_projections (R : Type) [CommSemiring R] [Nontrivial R]
    (hcut : ∀ n s, Computes (linPath R (n+2)) s → Computes (rootedCyclePoly R n) s)
    (herase : ∀ n s, Computes (rootedCyclePoly R n) s → Computes (linPath R n) s) :
    pathFam R ∈ VP R ↔ cycleFam R ∈ VP R := by
  constructor
  · apply vp_of_gate_transfer _ _ (fun n => n+2) 9 _ hcut
    intro n
    have h := square_bound n
    have hdeg := weight_degree (R := R) (@cycleEdge n)
    simp only [E, Fintype.card_option, Fintype.card_fin] at hdeg
    change n+2 ≤ n^9+9 ∧
      Fintype.card (Option (I n) × Option (I n)) ≤ n^9+9 ∧
      (rootedCyclePoly R n).totalDegree ≤ n^9+9
    simp only [I, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact ⟨by nlinarith, h, hdeg.trans (by nlinarith)⟩
  · apply vp_of_gate_transfer _ _ id 9 _ herase
    intro n
    have h := square_bound n
    have hdeg := weight_degree (R := R)
      (fun (τ : Equiv.Perm (I n)) (i : Fin n) => (τ i.castSucc, τ i.succ))
    simp only [Fintype.card_fin] at hdeg
    change n ≤ n^9+9 ∧ Fintype.card (I n × I n) ≤ n^9+9 ∧
      (linPath R n).totalDegree ≤ n^9+9
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    exact ⟨by nlinarith, by nlinarith, hdeg.trans (by nlinarith)⟩

end RootSplit
```
