```lean
namespace BoolMLCost
noncomputable section

variable {F V : Type} [Field F]

private def Good (l : ℕ → MvPolynomial V F) (i : ℕ) (p : MvPolynomial V F) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ a < i, ∃ b < i, p = l a + l b) ∨ (∃ a < i, ∃ b < i, p = l a * l b)

private theorem move {l m : ℕ → MvPolynomial V F} {i j p}
    (h : Good l i p) (hcopy : ∀ a < i, ∃ b < j, m b = l a) : Good m j p := by
  rcases h with hv | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inl ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))
  · obtain ⟨a', ha', ea⟩ := hcopy a ha
    obtain ⟨b', hb', eb⟩ := hcopy b hb
    exact Or.inr (Or.inr (Or.inr ⟨a', ha', b', hb', by simpa [ea, eb] using he⟩))

theorem join {p q : MvPolynomial V F} {s t : ℕ} (hp : Computes p s) (hq : Computes q t)
    (z : MvPolynomial V F) (hz : z = p+q ∨ z = p*q) : Computes z (s+t+1) := by
  obtain ⟨l, hl, a, ha, ea⟩ := hp
  obtain ⟨m, hm, b, hb, eb⟩ := hq
  let L := fun i => if i < s then l i else if i < s+t then m (i-s) else z
  have left (i) (hi : i < s) : L i = l i := by simp [L, hi]
  have right (i) (hi : i < t) : L (s+i) = m i := by
    simp [L, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have last : L (s+t) = z := by simp [L, show ¬ s+t < s by omega]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro i hi
  change Good L i (L i)
  by_cases h : i < s
  · rw [left i h]
    exact move (hl i h) fun j hj => ⟨j, hj, left j (hj.trans h)⟩
  by_cases k : i < s+t
  · have eqn : s+(i-s) = i := by omega
    rw [← eqn, right _ (by omega)]
    apply move (hm (i-s) (by omega))
    intro j hj
    exact ⟨s+j, by omega, right j (by omega)⟩
  · have eqn : i = s+t := by omega
    subst i
    rw [last]
    rcases hz with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, by omega, s+b, by omega, by rw [left a ha, right b hb, ea, eb, h]⟩))

theorem lit (c : F) : Computes (V := V) (C c) 1 :=
  ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c,rfl⟩), 0, by decide, rfl⟩

theorem var (v : V) : Computes (R := F) (X v) 1 :=
  ⟨fun _ => X v, fun _ _ => Or.inl ⟨v,rfl⟩, 0, by decide, rfl⟩

theorem complement (v : V) : Computes (1 - X v : MvPolynomial V F) 5 := by
  have hn := join (lit (V := V) (-1 : F)) (var (F := F) v) _ (Or.inr rfl)
  have hc := join (lit (V := V) (1 : F)) hn _ (Or.inl rfl)
  simpa [sub_eq_add_neg] using hc

def kernel {r : ℕ} (i : Fin r) : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F :=
  let y := X (Sum.inr i)
  let z := X (Sum.inl (Sum.inr i))
  (1-y)*(1-z) + y*z

theorem kernel_cost {r : ℕ} (i : Fin r) : Computes (kernel (V := V) (F := F) i) 15 :=
  join (join (complement _) (complement _) _ (Or.inr rfl))
    (join (var _) (var _) _ (Or.inr rfl)) _ (Or.inl rfl)

theorem product_cost {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (s : ℕ)
    (h : ∀ i ∈ u, Computes (p i) s) : Computes (∏ i ∈ u, p i) (u.card*(s+1)+1) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using (lit (V := V) (1 : F))
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hm := join (h i (by simp)) (ih fun j hj => h j (by simp [hj])) _ (Or.inr rfl)
    convert hm using 1 <;> omega

def oldVar {r : ℕ} : V ⊕ Fin r → (V ⊕ Fin r) ⊕ Fin r :=
  Sum.elim (fun v => .inl (.inl v)) Sum.inr

def verifier {r : ℕ} (q : MvPolynomial (V ⊕ Fin r) F) :=
  rename oldVar q * ∏ i : Fin r, kernel i

theorem verifier_cost {r s : ℕ} {q : MvPolynomial (V ⊕ Fin r) F} (h : Computes q s) :
    Computes (verifier q) (s + (r*16+1) + 1) := by
  have hp := product_cost Finset.univ (kernel (F := F) (V := V) (r := r)) 15 (fun i _ => kernel_cost i)
  simpa [verifier] using join (computes_rename oldVar h) hp _ (Or.inr rfl)

theorem kernel_degree {r : ℕ} (i : Fin r) : (kernel (V := V) (F := F) i).totalDegree ≤ 2 := by
  let y : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F := X (.inr i)
  let z : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F := X (.inl (.inr i))
  have hy : y.totalDegree ≤ 1 := by simp [y]
  have hz : z.totalDegree ≤ 1 := by simp [z]
  have hsub (p : MvPolynomial ((V ⊕ Fin r) ⊕ Fin r) F) (hp : p.totalDegree ≤ 1) :
      (1-p).totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (by simp) hp)
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (hsub y hy) (hsub z hz)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add hy hz)))

theorem product_degree {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (d : ℕ)
    (h : ∀ i ∈ u, (p i).totalDegree ≤ d) : (∏ i ∈ u, p i).totalDegree ≤ u.card*d := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem verifier_degree {r : ℕ} (q : MvPolynomial (V ⊕ Fin r) F) :
    (verifier q).totalDegree ≤ q.totalDegree + r*2 := by
  have hp := product_degree Finset.univ (kernel (F := F) (V := V) (r := r)) 2 (fun i _ => kernel_degree i)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_rename_le _ _) (by simpa using hp))

theorem absorb (a c k : ℕ) : ∃ b : ℕ, ∀ n : ℕ, c*(n^a+a+1)^k ≤ n^b+b := by
  let M := c*(a+2)^k
  let b := a*k+M
  refine ⟨b, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have hpow : n^a ≤ 1^a := by gcongr
    simp only [one_pow] at hpow
    have hu : n^a+a+1 ≤ a+2 := by omega
    have hM : c*(n^a+a+1)^k ≤ M := by dsimp [M]; gcongr
    dsimp [b]
    omega
  · have hn' : 2 ≤ n := by omega
    have hpos : 0 < n := by omega
    have ha : 1 ≤ n^a := by positivity
    have hmul := Nat.mul_le_mul_right (a+1) ha
    have hu : n^a+a+1 ≤ n^a*(a+2) := by nlinarith
    have hM : M ≤ n^M := calc
      M ≤ 2^M := (Nat.lt_two_pow_self).le
      _ ≤ n^M := by gcongr
    calc
      c*(n^a+a+1)^k ≤ c*(n^a*(a+2))^k := by gcongr
      _ = n^(a*k)*M := by dsimp [M]; rw [mul_pow, pow_mul]; ring
      _ ≤ n^(a*k)*n^M := Nat.mul_le_mul_left _ hM
      _ = n^b := (pow_add _ _ _).symm
      _ ≤ n^b+b := by omega

#check MvPolynomial.totalDegree_aeval_le
#check MvPolynomial.totalDegree_bind₁_le
#check MvPolynomial.totalDegree_finset_sum
#check MvPolynomial.totalDegree_sum
#check Nat.lt_two_pow_self
#check Polynomial.coeff_sum

end
end BoolMLCost
```
