```lean
namespace LBJoined

noncomputable def target (K I : Type) [Field K] [Fintype I] (n : ℕ) :
    MvPolynomial (I ⊕ I) K := ∑ i : I, X (Sum.inr i) * X (Sum.inl i)^n

end LBJoined

namespace LBFinite

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

end LBFinite

namespace LBVerify

abbrev Poly (K V : Type) [Field K] := MvPolynomial V K
abbrev Pxy (K I : Type) [Field K] := MvPolynomial (I ⊕ I) K

def Budget (K : Type) [Field K] (m : ℕ) {V : Type} [Fintype V] (f : MvPolynomial V K) :
    Prop :=
  ∃ (r : ℕ) (g : MvPolynomial (V ⊕ Fin r) K),
    Fintype.card V + r ≤ m ∧ g.totalDegree ≤ m ∧ Computes g m ∧
    f = ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) g

def Covers (K : Type) [Field K] (m s : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (f : MvPolynomial V K), Budget K m f → Computes f s

noncomputable def witnessTarget (K : Type) [Field K] (n : ℕ) : Pxy K (Fin n) :=
  ∑ i : Fin n, X (.inr i) * X (.inl i)^n

section Circuit

variable {K V : Type} [Field K]

def allowed (U : Set (Poly K V)) (p : Poly K V) : Prop :=
  (∃ i, p = X i) ∨ (∃ a, p = C a) ∨
    (∃ x ∈ U, ∃ y ∈ U, p = x + y) ∨ (∃ x ∈ U, ∃ y ∈ U, p = x * y)

theorem enlarge {U T : Set (Poly K V)} (h : U ⊆ T) {p} (hp : allowed U p) :
    allowed T p := by
  rcases hp with a | b | ⟨x, hx, y, hy, e⟩ | ⟨x, hx, y, hy, e⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl ⟨x, h hx, y, h hy, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, h hx, y, h hy, e⟩))

def prior (l : ℕ → Poly K V) (t : ℕ) : Set (Poly K V) :=
  {p | ∃ i < t, l i = p}

def Run (w : List (Poly K V)) : Prop :=
  ∃ l : ℕ → Poly K V, (∀ t < w.length, allowed (prior l t) (l t)) ∧
    ∀ p ∈ w, p ∈ prior l w.length

theorem empty_run : Run ([] : List (Poly K V)) :=
  ⟨fun _ => 0, by simp, by simp⟩

theorem push {w : List (Poly K V)} {p} (hp : allowed {a | a ∈ w} p) (hw : Run w) :
    Run (p :: w) := by
  obtain ⟨l, hl, hall⟩ := hw
  let q (i : ℕ) := if i < w.length then l i else p
  have keep (t : ℕ) (ht : t ≤ w.length) : prior l t ⊆ prior q t := by
    rintro a ⟨i, hi, he⟩
    exact ⟨i, hi, by simpa [q, hi.trans_le ht] using he⟩
  refine ⟨q, ?_, ?_⟩
  · intro t h
    change t < w.length + 1 at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with ht | rfl
    · simpa [q, ht] using enlarge (keep t ht.le) (hl t ht)
    · have hsub : {a | a ∈ w} ⊆ prior q w.length :=
        fun a ha => keep _ le_rfl (hall a ha)
      simpa [q] using enlarge hsub hp
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨w.length, Nat.lt_succ_self _, by simp [q]⟩
    · obtain ⟨i, hi, he⟩ := keep _ le_rfl (hall a ha)
      exact ⟨i, Nat.lt_succ_of_lt hi, he⟩

theorem wvar {w : List (Poly K V)} (j : V) (hw : Run w) : Run (X j :: w) :=
  push (Or.inl ⟨j, rfl⟩) hw

theorem wconst {w : List (Poly K V)} (a : K) (hw : Run w) : Run (C a :: w) :=
  push (Or.inr (Or.inl ⟨a, rfl⟩)) hw

theorem wadd {w : List (Poly K V)} {a b} (ha : a ∈ w) (hb : b ∈ w) (hw : Run w) :
    Run ((a+b) :: w) :=
  push (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩))) hw

theorem wmul {w : List (Poly K V)} {a b} (ha : a ∈ w) (hb : b ∈ w) (hw : Run w) :
    Run ((a*b) :: w) :=
  push (Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, rfl⟩))) hw

theorem output {w : List (Poly K V)} (hw : Run w) {p} (hp : p ∈ w) :
    Computes p w.length := by
  obtain ⟨l, hl, hall⟩ := hw
  refine ⟨l, ?_, hall p hp⟩
  intro t ht
  rcases hl t ht with a | b | ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, he⟩ |
    ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, he⟩
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, he⟩))

theorem pad {p : Poly K V} {s m : ℕ} (h : Computes p s) (hm : s ≤ m) : Computes p m := by
  obtain ⟨l, hg, o, ho, hout⟩ := h
  let l' (t : ℕ) := if t < s then l t else C (0 : K)
  have old {t : ℕ} (ht : t < s) : l' t = l t := by simp [l', ht]
  refine ⟨l', ?_, o, ho.trans_le hm, (old ho).trans hout⟩
  intro t _
  by_cases ht : t < s
  · rw [old ht]
    rcases hg t ht with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rwa [old (hi.trans ht), old (hj.trans ht)]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rwa [old (hi.trans ht), old (hj.trans ht)]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [l', ht]⟩)

end Circuit

end LBVerify

namespace LBCapstone

open LBVerify LBFinite

theorem targetLower {K I : Type} [Field K] [Fintype I] {s k : ℕ}
    (liftCircuit : ∀ {s d : ℕ}, Computes (LBJoined.target K I d) s →
      Nonempty (Tape K I (3*s) (fun i => (X i)^d)))
    (fiberBound : ∀ {q k : ℕ}, 1 ≤ k → Tape K I q (fun i => (X i)^(2^k)) →
      Fintype.card I * k ≤ q)
    (h : Computes (LBJoined.target K I (2^k)) s) : Fintype.card I * k ≤ 3*s := by
  by_cases hk : 1 ≤ k
  · obtain ⟨T⟩ := liftCircuit h
    exact fiberBound hk T
  · simp [show k = 0 by omega]

theorem coverLower (K : Type) [Field K] (k s : ℕ)
    (budget : Budget K (16*2^k) (witnessTarget K (2^k)))
    (hard : ∀ {s}, Computes (LBJoined.target K (Fin (2^k)) (2^k)) s →
      Fintype.card (Fin (2^k)) * k ≤ 3*s)
    (hc : Covers K (16*2^k) s) : 2^k*k ≤ 3*s := by
  simpa only [Fintype.card_fin] using hard (hc _ _ budget)

theorem noAffineCover (K : Type) [Field K]
    (bound : ∀ k s, Covers K (16*2^k) s → 2^k*k ≤ 3*s) (a b : ℕ) :
    ∃ m, ¬ Covers K m (a*m+b) := by
  let k := 48*a + 3*b + 1
  let n := 2^k
  refine ⟨16*n, fun h => ?_⟩
  have hs : n*k ≤ 3*(a*(16*n)+b) := bound k _ h
  have hn : 1 ≤ n := Nat.one_le_pow _ _ (by decide)
  have hb : 3*b ≤ n*(3*b) := by simpa using Nat.mul_le_mul_right (3*b) hn
  dsimp only [k] at hs
  nlinarith only [hs, hn, hb]

theorem growProduct {K V : Type} [Field K] {w : List (Poly K V)} (hw : Run w)
    {b x : Poly K V} (hb : b ∈ w) (hx : x ∈ w) (d : ℕ) :
    ∃ v : List (Poly K V), Run v ∧ v.length = w.length+d ∧ b*x^d ∈ v ∧
      ∀ a ∈ w, a ∈ v := by
  induction d with
  | zero => exact ⟨w, hw, rfl, by simpa using hb, fun _ h => h⟩
  | succ d ih =>
    obtain ⟨v, hv, hl, hp, hkeep⟩ := ih
    refine ⟨(b*x^d)*x :: v, wmul hp (hkeep x hx) hv, by simp [hl, Nat.add_assoc], ?_,
      fun a ha => List.mem_cons_of_mem _ (hkeep a ha)⟩
    rw [pow_succ, ← mul_assoc]
    exact List.mem_cons_self ..

noncomputable def partialTarget {K I : Type} [Field K] (T : Finset I) (d : ℕ) :
    Pxy K I := ∑ i ∈ T, X (.inr i) * X (.inl i)^d

theorem buildTarget {K I : Type} [Field K] (T : Finset I) (d : ℕ) :
    ∃ w : List (Pxy K I), Run w ∧ w.length = 1+T.card*(d+3) ∧ partialTarget T d ∈ w := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[0], ?_, by simp, by simp [partialTarget]⟩
    simpa using wconst (0 : K) (empty_run (K := K) (V := I ⊕ I))
  | @insert j T hj ih =>
    obtain ⟨w, hw, hl, hp⟩ := ih
    let x : Pxy K I := X (.inl j)
    let y : Pxy K I := X (.inr j)
    have hxy : Run (x :: y :: w) := wvar _ (wvar _ hw)
    obtain ⟨v, hv, hlen, hterm, hkeep⟩ := growProduct hxy
      (show y ∈ x :: y :: w by simp) (show x ∈ x :: y :: w by simp) d
    have hprev : partialTarget T d ∈ v := hkeep _ (by simp [hp])
    refine ⟨(y*x^d + partialTarget T d) :: v, wadd hterm hprev hv, ?_, ?_⟩
    · simp only [List.length_cons, hlen, hl, Finset.card_insert_of_notMem hj, Nat.add_mul,
        Nat.one_mul]
      omega
    · have he : partialTarget (K := K) (insert j T) d = y*x^d + partialTarget T d := by
        simp [partialTarget, hj, x, y]
      rw [he]
      exact List.mem_cons_self ..

theorem targetSize (K : Type) [Field K] (n : ℕ) :
    Computes (witnessTarget K n) (1+n*(n+3)) := by
  obtain ⟨w, hw, hl, hp⟩ := buildTarget (K := K) (Finset.univ : Finset (Fin n)) n
  have he : w.length = 1+n*(n+3) := by simpa using hl
  rw [← he]
  exact output hw hp

noncomputable def targetFamily (K : Type) [Field K] : Family K where
  vars n := Fin n ⊕ Fin n
  poly := witnessTarget K

theorem target_mem_VP (K : Type) [Field K] : targetFamily K ∈ VP K := by
  refine ⟨4, fun n => ?_⟩
  have hsize : 1+n*(n+3) ≤ n^4+4 := by
    by_cases h : n ≤ 1
    · interval_cases n <;> decide
    · have hn : 2 ≤ n := by omega
      have h3 : 3 ≤ n*n := by nlinarith only [Nat.mul_le_mul hn hn]
      have hstep : n+3 ≤ n*n*n := by nlinarith only [hn, Nat.mul_le_mul_right n h3]
      nlinarith only [Nat.mul_le_mul_left n hstep]
  have hdeg : (witnessTarget K n).totalDegree ≤ n+1 := by
    unfold witnessTarget
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    have hp := totalDegree_pow (X (Sum.inl i) : Pxy K (Fin n)) n
    simp only [totalDegree_X, Nat.mul_one] at hp ⊢
    omega
  change Fintype.card (Fin n ⊕ Fin n) ≤ n^4+4 ∧
    (witnessTarget K n).totalDegree ≤ n^4+4 ∧ Computes (witnessTarget K n) (n^4+4)
  simp only [Fintype.card_sum, Fintype.card_fin]
  exact ⟨by nlinarith only [hsize, Nat.zero_le (n*n)], hdeg.trans (by
    nlinarith only [hsize, Nat.zero_le (n*n)]), pad (targetSize K n) hsize⟩

end LBCapstone
```
