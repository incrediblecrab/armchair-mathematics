```lean
namespace FiberCompression

private def Gate {F V : Type} [CommSemiring F]
    (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyGate {F V : Type} [CommSemiring F]
    {l m : ℕ → MvPolynomial V F} (o s : ℕ)
    (read : ∀ i < s, m (o+i) = l i) (valid : ∀ i < s, Gate l i)
    (k : ℕ) (hk : k < s) : Gate m (o+k) := by
  unfold Gate
  rw [read k hk]
  rcases valid k hk with hv | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨o+i, by omega, o+j, by omega, by
      rw [read i (by omega), read j (by omega)]
      exact he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨o+i, by omega, o+j, by omega, by
      rw [read i (by omega), read j (by omega)]
      exact he⟩))

private theorem weightedAdd {F V : Type} [CommSemiring F]
    {p q : MvPolynomial V F} {s t b : ℕ}
    (hp : Computes p s) (hq : Computes q t) (c : F) (hb : s+t+3 ≤ b) :
    Computes (C c * p + q) b := by
  obtain ⟨l, hl, u, hu, hou⟩ := hp
  obtain ⟨g, hg, v, hv, hov⟩ := hq
  let m (i : ℕ) := if i < s then l i else if i < s+t then g (i-s)
    else if i = s+t then C c else if i = s+t+1 then C c * p else C c * p + q
  have left (i : ℕ) (hi : i < s) : m i = l i := by simp [m, hi]
  have right (i : ℕ) (hi : i < t) : m (s+i) = g i := by
    simp [m, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have scalar : m (s+t) = C c := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  have prodSlot : m (s+t+1) = C c * p := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  have last (i : ℕ) (hi : s+t+2 ≤ i) : m i = C c * p + q := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  refine ⟨m, ?_, s+t+2, by omega, last _ le_rfl⟩
  intro i _
  change Gate m i
  by_cases hil : i < s
  · have hr (j : ℕ) (hj : j < s) : m (0+j) = l j := by simpa using left j hj
    simpa only [Nat.zero_add] using copyGate 0 s hr hl i hil
  by_cases hir : i < s+t
  · have h := copyGate s t right hg (i-s) (by omega)
    rwa [show s+(i-s) = i by omega] at h
  by_cases he : i = s+t
  · subst i
    exact Or.inr (Or.inl ⟨c, scalar⟩)
  by_cases he' : i = s+t+1
  · subst i
    exact Or.inr (Or.inr (Or.inr ⟨s+t, by omega, u, by omega, by
      rw [prodSlot, scalar, left u hu, hou]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨s+t+1, by omega, s+v, by omega, by
      rw [last i (by omega), prodSlot, right v hv, hov]⟩))

theorem computes_weighted_sum {F V : Type} [CommSemiring F] {s : ℕ}
    (k : ℕ) (p : Fin k → MvPolynomial V F) (c : Fin k → F)
    (hp : ∀ j, Computes (p j) s) (b : ℕ) (hb : 1+k*(s+3) ≤ b) :
    Computes (∑ j, C (c j) * p j) b := by
  induction k generalizing b with
  | zero =>
    have hz : Computes (0 : MvPolynomial V F) b :=
      ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by simpa using hb, rfl⟩
    simpa using hz
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun j => p j.succ) (fun j => c j.succ)
      (fun j => hp j.succ) (1+k*(s+3)) le_rfl
    apply weightedAdd (hp 0) ht (c 0)
    calc
      s+(1+k*(s+3))+3 = 1+(k+1)*(s+3) := by ring
      _ ≤ b := hb

private theorem compress {F E I : Type} (K : Type) [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype I]
    (v : I → E) :
    ∃ (k : ℕ) (pick : Fin k → I), k ≤ Module.finrank K E ∧
      ∃ c : Fin k → K, (∑ i, v i) = ∑ j, c j • v (pick j) := by
  classical
  let T {k : ℕ} (a : Fin k → I) : Submodule K E :=
    Submodule.span K (Set.range fun j => v (a j))
  have select (s : Finset I) : ∃ (k : ℕ) (a : Fin k → I),
      k ≤ Module.finrank K (T a) ∧ ∀ i ∈ s, v i ∈ T a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Fin.elim0, Nat.zero_le _, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨k, a, hk, hs⟩ := ih
      by_cases hi : v i ∈ T a
      · refine ⟨k, a, hk, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hi
        · exact hs j hj
      · let b : Fin (k+1) → I := Fin.cons i a
        have hle : T a ≤ T b := by
          apply Submodule.span_le.mpr
          rintro _ ⟨j, rfl⟩
          apply Submodule.subset_span
          exact ⟨j.succ, by simp [b]⟩
        have hnew : v i ∈ T b := by
          apply Submodule.subset_span
          exact ⟨0, by simp [b]⟩
        have hlt : T a < T b := lt_of_le_not_ge hle fun h => hi (h hnew)
        have hr : Module.finrank K (T a) < Module.finrank K (T b) := by
          first | exact Submodule.finrank_lt_finrank_of_lt hlt | exact?
        refine ⟨k+1, b, by omega, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hnew
        · exact hle (hs j hj)
  obtain ⟨k, a, hk, ha⟩ := select Finset.univ
  refine ⟨k, a, hk.trans (Submodule.finrank_le _), ?_⟩
  have rep (x : E) (hx : x ∈ Submodule.span K (Set.range fun j => v (a j))) :
      ∃ c : Fin k → K, x = ∑ j, c j • v (a j) := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      refine ⟨fun i => if i = j then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [hij]
      · simp
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨c, hc⟩ := ix
      obtain ⟨d, hd⟩ := iy
      exact ⟨fun j => c j + d j, by simp only [hc, hd, add_smul, Finset.sum_add_distrib]⟩
    | smul r x _ ix =>
      obtain ⟨c, hc⟩ := ix
      exact ⟨fun j => r * c j, by simp only [hc, Finset.smul_sum, mul_smul]⟩
  exact rep _ ((T a).sum_mem fun i hi => ha i hi)

-- The sum needs at most dim(U) of the original circuits, even if the
-- index set is exponentially larger. Only the scalar weights are new.
theorem computes_sum_of_subspace {F V I : Type} [Field F] [Fintype I] {s : ℕ}
    (p : I → MvPolynomial V F) (U : Submodule F (MvPolynomial V F))
    [FiniteDimensional F U] (hU : ∀ i, p i ∈ U) (hp : ∀ i, Computes (p i) s) :
    Computes (∑ i, p i) (1 + Module.finrank F U * (s+3)) := by
  classical
  let v (i : I) : U := ⟨p i, hU i⟩
  obtain ⟨k, a, hk, c, he⟩ := compress (F := F) F v
  have he' : (∑ i, p i) = ∑ j, C (c j) * p (a j) := by
    have hh := congrArg U.subtype he
    simpa only [map_sum, map_smul, Submodule.subtype_apply, v, Algebra.smul_def] using hh
  rw [he']
  exact computes_weighted_sum k (fun j => p (a j)) c (fun j => hp (a j)) _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)

theorem boolean_sum_computes_of_fiber_space {F V : Type} [Field F] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s)
    (U : Submodule F (MvPolynomial V F)) [FiniteDimensional F U]
    (hU : ∀ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p ∈ U) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p) (1 + Module.finrank F U * (s+3)) := by
  classical
  let A (e : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  apply computes_sum_of_subspace (fun e => A e p) U hU
  intro e
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun j => A e (l j), ?_, k, hk, congrArg (A e) hout⟩
  intro j hj
  rcases hl j hj with ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨u, hu, v, hv, ha⟩ | ⟨u, hu, v, hv, hm⟩
  · cases x with
    | inl x => exact Or.inl ⟨x, by simp [A, hx]⟩
    | inr i =>
      cases h : e i with
      | false => exact Or.inr (Or.inl ⟨0, by simp [A, hx, h]⟩)
      | true => exact Or.inr (Or.inl ⟨1, by simp [A, hx, h]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [A, hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, by simp [hm]⟩))

end FiberCompression
```
