```lean
namespace BorchardtTape

variable {V : Type}
local notation "Pol" => MvPolynomial V ℚ

theorem const_gate (c : ℚ) : Computes (C c : Pol) 1 :=
  ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c, rfl⟩), 0, by decide, rfl⟩

theorem var_gate (v : V) : Computes (X v : Pol) 1 :=
  ⟨fun _ => X v, fun _ _ => Or.inl ⟨v, rfl⟩, 0, by decide, rfl⟩

theorem join_gate (op : Pol → Pol → Pol) (hop : op = (· + ·) ∨ op = (· * ·))
    {p q : Pol} {a b : ℕ} (hp : Computes p a) (hq : Computes q b) :
    Computes (op p q) (a + b + 1) := by
  obtain ⟨l, hl, i, hi, hpi⟩ := hp
  obtain ⟨m, hm, j, hj, hqj⟩ := hq
  let tape (t : ℕ) := if t < a then l t else if t < a + b then m (t-a) else op p q
  have left (t : ℕ) (ht : t < a) : tape t = l t := by simp [tape, ht]
  have right (t : ℕ) (ht : t < b) : tape (a+t) = m t := by
    simp [tape, show ¬ a+t < a by omega, show a+t < a+b by omega]
  have last : tape (a+b) = op p q := by simp [tape, show ¬ a+b < a by omega]
  refine ⟨tape, ?_, a+b, by omega, last⟩
  intro t ht
  by_cases h₁ : t < a
  · rw [left t h₁]
    rcases hl t h₁ with h | h | ⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, by
        simpa only [left u (hu.trans h₁), left v (hv.trans h₁)] using h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, by
        simpa only [left u (hu.trans h₁), left v (hv.trans h₁)] using h⟩))
  · by_cases h₂ : t < a+b
    · obtain ⟨k, rfl⟩ : ∃ k, t = a+k := ⟨t-a, by omega⟩
      have hk : k < b := by omega
      rw [right k hk]
      rcases hm k hk with h | h | ⟨u, hu, v, hv, h⟩ | ⟨u, hu, v, hv, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨a+u, by omega, a+v, by omega, by
          simpa only [right u (hu.trans hk), right v (hv.trans hk)] using h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a+u, by omega, a+v, by omega, by
          simpa only [right u (hu.trans hk), right v (hv.trans hk)] using h⟩))
    · have he : t = a+b := by omega
      subst t
      have hlout : tape i = p := (left i hi).trans hpi
      have hrout : tape (a+j) = q := (right j hj).trans hqj
      rcases hop with hop | hop
      · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, a+j, by omega, by
          rw [last, hlout, hrout, hop]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, a+j, by omega, by
          rw [last, hlout, hrout, hop]⟩))

theorem weighted_product {I : Type} (s : Finset I) (v : I → V) (c : ℚ) :
    Computes (C c * ∏ i ∈ s, (X (v i) : Pol)) (1 + 2*s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const_gate (V := V) c)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_left_comm]
    convert join_gate (· * ·) (Or.inr rfl) (var_gate (v i)) ih using 1 <;> ring

theorem sum_gate {I : Type} (s : Finset I) (p : I → Pol) {b : ℕ}
    (h : ∀ i, Computes (p i) b) :
    Computes (∑ i ∈ s, p i) (1 + s.card * (b+1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const_gate (V := V) 0)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    convert join_gate (· + ·) (Or.inl rfl) (h i) ih using 1 <;> ring

theorem table_computes {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (v : I → J → V) (w : (I → J) → ℚ) :
    Computes (∑ c : I → J, C (w c) * ∏ i : I, (X (v i (c i)) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  simpa using sum_gate (V := V) Finset.univ
    (fun c : I → J => C (w c) * ∏ i : I, (X (v i (c i)) : Pol))
    (fun c => weighted_product Finset.univ (fun i => v i (c i)) (w c))

theorem grouped_computes {I J E : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [Fintype E] (v : I → J → V) (key : E → I → J) (weight : E → ℚ) :
    Computes (∑ e : E, C (weight e) * ∏ i : I, (X (v i (key e i)) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  let w (c : I → J) : ℚ := ∑ e : E, if key e = c then weight e else 0
  let M (c : I → J) : Pol := ∏ i : I, X (v i (c i))
  have hs : (∑ c : I → J, C (w c) * M c) = ∑ e : E, C (weight e) * M (key e) := by
    calc
      _ = ∑ c : I → J, ∑ e : E, if key e = c then C (weight e) * M c else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [w, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : key e = c <;> simp [h]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp
  change Computes (∑ e : E, C (weight e) * M (key e)) _
  rw [← hs]
  exact table_computes v w

theorem mixed_permanent_computes {I K J : Type} [Fintype I] [Fintype K] [Fintype J]
    [DecidableEq I] [DecidableEq K] [DecidableEq J] (v : I → J → V) (d : K → J → ℚ) :
    Computes (∑ σ : ((I ⊕ K) ≃ J), C (∏ k : K, d k (σ (.inr k))) *
      ∏ i : I, (X (v i (σ (.inl i))) : Pol))
      (1 + Fintype.card J ^ Fintype.card I * ((1 + 2*Fintype.card I) + 1)) := by
  classical
  exact grouped_computes v (fun (σ : (I ⊕ K) ≃ J) i => σ (.inl i))
    (fun σ => ∏ k : K, d k (σ (.inr k)))

-- Choosing one permutation per distinct left image gives an identity submatrix
-- of the permutation-indicator tensor flattened across these two row sets.
theorem cut_diagonal {I K J S : Type} (p : S → ((I ⊕ K) ≃ J))
    (distinct : Function.Injective (fun s => Set.range (fun i : I => p s (.inl i))))
    (s t : S) :
    Function.Bijective (Sum.elim (fun i : I => p s (.inl i)) (fun k : K => p t (.inr k))) ↔
      s = t := by
  have compl (f : I ⊕ K → J) (hf : Function.Bijective f) (j : J) :
      (∃ i : I, f (.inl i) = j) ↔ ¬ ∃ k : K, f (.inr k) = j := by
    constructor
    · rintro ⟨i, hi⟩ ⟨k, hk⟩
      cases hf.1 (hi.trans hk.symm)
    · intro h
      obtain ⟨i | k, he⟩ := hf.2 j
      · exact ⟨i, he⟩
      · exact (h ⟨k, he⟩).elim
  constructor
  · intro h
    apply distinct
    apply Set.ext
    intro j
    exact (compl _ h j).trans (compl (p t) (p t).bijective j).symm
  · intro h
    subst t
    have he : Sum.elim (fun i : I => p s (.inl i)) (fun k : K => p s (.inr k)) = ⇑(p s) := by
      funext x
      cases x <;> rfl
    rw [he]
    exact (p s).bijective

end BorchardtTape
```
