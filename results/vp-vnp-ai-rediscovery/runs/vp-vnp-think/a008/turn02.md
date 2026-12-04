```lean
namespace LocalBudget

structure Test (F : Type) [CommSemiring F] where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  verifier : MvPolynomial (vars ⊕ Fin bits) F

attribute [instance] Test.fin

variable {F : Type} [CommSemiring F]

noncomputable def target (c : Test F) : MvPolynomial c.vars F :=
  ∑ e : Fin c.bits → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0) c.verifier

def Fits (c : Test F) (s : ℕ) : Prop :=
  Fintype.card (c.vars ⊕ Fin c.bits) ≤ s ∧
    c.verifier.totalDegree ≤ s ∧ Computes c.verifier s

def Small (c : Test F) (s : ℕ) : Prop :=
  Fintype.card c.vars ≤ s ∧ (target c).totalDegree ≤ s ∧ Computes (target c) s

private theorem pad {V : Type} {p : MvPolynomial V F} {s t : ℕ}
    (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  refine ⟨fun i => if i < s then l i else 0, ?_, o, ho.trans_le hst, by simpa [ho] using hout⟩
  intro k _
  by_cases hk : k < s
  · simp only [if_pos hk]
    rcases hl k hk with h | h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        simpa [hi.trans hk, hj.trans hk] using he⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        simpa [hi.trans hk, hj.trans hk] using he⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hk]⟩)

private theorem fits_mono {c : Test F} {s t : ℕ} (h : Fits c s) (hst : s ≤ t) :
    Fits c t :=
  ⟨h.1.trans hst, h.2.1.trans hst, pad h.2.2 hst⟩

private theorem small_mono {c : Test F} {s t : ℕ} (h : Small c s) (hst : s ≤ t) :
    Small c t :=
  ⟨h.1.trans hst, h.2.1.trans hst, pad h.2.2 hst⟩

private theorem absorb (u a : ℕ) :
    ∃ b : ℕ, ∀ n : ℕ, (n ^ u + u) ^ a + a ≤ n ^ b + b := by
  let b := (u + 1) * a + (1 + u) ^ a + a
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hn' : n ^ u ≤ 1 := by simpa using Nat.pow_le_pow_left hn u
    have h := Nat.pow_le_pow_left (Nat.add_le_add_right hn' u) a
    have hb : (1 + u) ^ a + a ≤ b := by dsimp only [b]; omega
    omega
  · have h2 : 2 ≤ n := by omega
    have aux (i : ℕ) : i ≤ 2 ^ i := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ]
        have hpos : 0 < (2 : ℕ) ^ i := pow_pos (by decide) _
        omega
    have hu := (aux u).trans (Nat.pow_le_pow_left h2 u)
    have hbase : n ^ u + u ≤ n ^ (u + 1) := by
      rw [pow_succ]
      have hmul := Nat.mul_le_mul_left (n ^ u) h2
      omega
    have hpow := Nat.pow_le_pow_left hbase a
    rw [← pow_mul] at hpow
    have hexp : (u + 1) * a ≤ b := by dsimp only [b]; omega
    have ha : a ≤ b := by dsimp only [b]; omega
    exact Nat.add_le_add
      (hpow.trans (Nat.pow_le_pow_right (by omega : 0 < n) hexp)) ha

-- Choosing instances at distinct indices gives one family defeating every exponent.
private theorem strict_of_spaced
    (H : ∀ a t : ℕ, ∃ n : ℕ, t ≤ n ∧
      ∃ c : Test F, Fits c n ∧ ¬ Small c (n ^ a + a)) :
    VP F ⊂ VNP F := by
  classical
  choose N low bad using H
  let I : ℕ → ℕ := Nat.rec (N 0 0) (fun k last => N (k + 1) (last + 1))
  have hI : StrictMono I := strictMono_nat_of_lt_succ fun k => by
    change I k < N (k + 1) (I k + 1)
    exact low (k + 1) (I k + 1)
  have ex (k : ℕ) : ∃ c : Test F, Fits c (I k) ∧ ¬ Small c (I k ^ k + k) := by
    cases k with
    | zero => exact bad 0 0
    | succ k => exact bad (k + 1) (I k + 1)
  choose C hC hnC using ex
  let d : Test F := { vars := Fin 0, bits := 0, verifier := 0 }
  have hd : Fits d 1 := by
    refine ⟨by simp [d], by simp [d], ?_⟩
    exact ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩
  let T (n : ℕ) : Test F := if h : ∃ k, I k = n then C h.choose else d
  have atI (k : ℕ) : T (I k) = C k := by
    have hh : ∃ j, I j = I k := ⟨k, rfl⟩
    simp only [T, dif_pos hh, hI.injective hh.choose_spec]
  have fits (n : ℕ) : Fits (T n) (n ^ 1 + 1) := by
    rw [pow_one]
    by_cases h : ∃ j, I j = n
    · rw [← h.choose_spec, atI]
      exact fits_mono (hC h.choose) (by omega)
    · rw [show T n = d from dif_neg h]
      exact fits_mono hd (by omega)
  let f : Family F := { vars := fun n => (T n).vars, poly := fun n => target (T n) }
  have hf : f ∈ VNP F :=
    ⟨fun n => (T n).bits, fun n => (T n).verifier, ⟨1, fits⟩, fun _ => rfl⟩
  refine ⟨vp_subset_vnp F, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h hf
  have sm : Small (T (I a)) (I a ^ a + a) := ha (I a)
  rw [atI] at sm
  exact hnC a sm

theorem strict_iff_budget_obstruction :
    VP F ⊂ VNP F ↔ ∀ a : ℕ, ∃ (m : ℕ) (c : Test F),
      Fits c m ∧ ¬ Small c (m ^ a + a) := by
  classical
  constructor
  · intro h a
    by_contra hex
    have bound (m : ℕ) (c : Test F) (hc : Fits c m) : Small c (m ^ a + a) := by
      by_contra hn
      exact hex ⟨m, c, hc, hn⟩
    apply h.2
    intro f hf
    obtain ⟨r, g, ⟨u, hu⟩, he⟩ := hf
    obtain ⟨b, hb⟩ := absorb u a
    refine ⟨b, fun n => ?_⟩
    let c : Test F :=
      { vars := f.vars n, fin := f.fin n, bits := r n, verifier := g n }
    have hfit : Fits c (n ^ u + u) := hu n
    have hout : target c = f.poly n := (he n).symm
    rw [← hout]
    exact small_mono (bound _ c hfit) (hb n)
  · intro H
    apply strict_of_spaced
    intro a t
    let b := max a (t ^ a + a)
    obtain ⟨m, c, hf, hn⟩ := H b
    refine ⟨max t m, le_max_left _ _, c, fits_mono hf (le_max_right _ _),
      fun hs => hn (small_mono hs ?_)⟩
    by_cases hm : m ≤ t
    · rw [max_eq_left hm]
      have hb : t ^ a + a ≤ b := le_max_right _ _
      omega
    · rw [max_eq_right (by omega : t ≤ m)]
      have hab : a ≤ b := le_max_left _ _
      exact Nat.add_le_add (Nat.pow_le_pow_right (by omega : 0 < m) hab) hab

end LocalBudget
```
