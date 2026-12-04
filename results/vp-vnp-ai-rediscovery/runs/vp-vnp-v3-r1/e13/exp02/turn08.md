```lean
namespace ML
noncomputable section

variable {F V : Type} [Field F] {r k : ℕ}

def bit (w : Fin r → Bool) : MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => if w i then 1 else 0)

def factor (b : Bool) (i : Fin r) : MvPolynomial (V ⊕ Fin r) F :=
  if b then X (.inr i) else 1 - X (.inr i)

def table (f : (Fin r → Bool) → MvPolynomial V F) : MvPolynomial (V ⊕ Fin r) F :=
  ∑ e, rename Sum.inl (f e) * ∏ i, factor (e i) i

@[simp] theorem bit_lift (w : Fin r → Bool) (p : MvPolynomial V F) :
    bit w (rename Sum.inl p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all [bit]

def coord (S : Finset (Fin r)) (i : Fin r) : MvPolynomial (V ⊕ Fin r) F :=
  if i ∈ S then X (.inr i) else 1

def term (c : MvPolynomial V F) (S : Finset (Fin r)) : MvPolynomial (V ⊕ Fin r) F :=
  rename Sum.inl c * ∏ i, coord S i

def Multi (p : MvPolynomial (V ⊕ Fin r) F) : Prop :=
  ∃ c : Finset (Fin r) → MvPolynomial V F, p = ∑ S, term (c S) S

theorem interpolate_term (c : MvPolynomial V F) (S : Finset (Fin r)) :
    table (fun e => bit e (term c S)) = term c S := by
  classical
  let K (i : Fin r) (b : Bool) : MvPolynomial (V ⊕ Fin r) F :=
    (if i ∈ S then (if b then 1 else 0) else 1) * factor b i
  have hK (e : Fin r → Bool) (i : Fin r) :
      rename (Sum.inl : V → V ⊕ Fin r) (bit e (coord S i)) * factor (e i) i = K i (e i) := by
    by_cases hi : i ∈ S <;> cases he : e i <;> simp [bit, coord, K, hi, he]
  have hk (i : Fin r) : ∑ b : Bool, K i b = coord S i := by
    rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
    by_cases hi : i ∈ S <;> simp [K, coord, factor, hi]
  have distribute : (∏ i, ∑ b : Bool, K i b) = ∑ e : Fin r → Bool, ∏ i, K i (e i) := by
    first | exact Fintype.prod_sum K | exact?
  calc
    table (fun e => bit e (term c S)) =
        ∑ e : Fin r → Bool, rename Sum.inl c * ∏ i, K i (e i) := by
      unfold table term
      apply Finset.sum_congr rfl
      intro e _
      simp only [map_mul, bit_lift, map_prod, mul_assoc, ← Finset.prod_mul_distrib, hK]
    _ = term c S := by rw [← Finset.mul_sum, ← distribute]; simp only [hk, term]

theorem table_sum {I : Type} (u : Finset I) (f : I → (Fin r → Bool) → MvPolynomial V F) :
    table (fun e => ∑ i ∈ u, f i e) = ∑ i ∈ u, table (f i) := by
  classical
  simp only [table, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem recover {p : MvPolynomial (V ⊕ Fin r) F} (h : Multi p) :
    table (fun e => bit e p) = p := by
  obtain ⟨c, rfl⟩ := h
  simp only [map_sum]
  rw [table_sum (f := fun S e => bit e (term (c S) S))]
  simp only [interpolate_term]

theorem bit_cost (w : Fin r → Bool) {p : MvPolynomial (V ⊕ Fin r) F} {s : ℕ}
    (h : Computes p s) : Computes (bit w p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  refine ⟨fun i => bit w (l i), ?_, k, hk, congrArg (bit w) hout⟩
  intro i hi
  rcases hl i hi with ⟨v,hv⟩ | ⟨c,hc⟩ | ⟨a,ha,b,hb,he⟩ | ⟨a,ha,b,hb,he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, bit]⟩
    | inr j =>
      cases hw : w j with
      | false => exact Or.inr (Or.inl ⟨0, by simp [hv, bit, hw]⟩)
      | true => exact Or.inr (Or.inl ⟨1, by simp [hv, bit, hw]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc, bit]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,ha,b,hb,by simp [he]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,ha,b,hb,by simp [he]⟩))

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

theorem sum_cost {I : Type} (u : Finset I) (p : I → MvPolynomial V F) (s : ℕ)
    (h : ∀ i ∈ u, Computes (p i) s) : Computes (∑ i ∈ u, p i) (u.card*(s+1)+1) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    have hz : Computes (C (0:F) : MvPolynomial V F) 1 :=
      ⟨_, fun _ _ => Or.inr (Or.inl ⟨0,rfl⟩), 0, by decide, rfl⟩
    simpa using hz
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    have hm := join (h i (by simp)) (ih fun j hj => h j (by simp [hj])) _ (Or.inl rfl)
    convert hm using 1 <;> omega

theorem conditioned_of_decode
    (dec : ∀ {s : ℕ} (f : (Fin r → Bool) → MvPolynomial V F),
      Computes (table f) s → Computes (∑ e, f e) (s*((r+1)*(2*(r+1)+1))+2))
    {p : MvPolynomial ((V ⊕ Fin r) ⊕ Fin k) F} {s : ℕ}
    (hp : Computes p s) (hm : ∀ b : Fin k → Bool, Multi (bit b p)) :
    Computes (∑ b : Fin k → Bool, ∑ e : Fin r → Bool, bit e (bit b p))
      (2^k * (s*((r+1)*(2*(r+1)+1))+3)+1) := by
  classical
  have branch (b : Fin k → Bool) :
      Computes (∑ e : Fin r → Bool, bit e (bit b p)) (s*((r+1)*(2*(r+1)+1))+2) := by
    apply dec
    rw [recover (hm b)]
    exact bit_cost b hp
  simpa using sum_cost Finset.univ _ _ (fun b _ => branch b)

end
end ML
```
