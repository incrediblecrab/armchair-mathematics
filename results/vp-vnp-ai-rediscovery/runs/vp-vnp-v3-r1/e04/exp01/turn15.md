```lean
namespace UniversalVerifier

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

def CoversSums {F : Type} [Field F] (u : Family F) : Prop :=
  ∀ (m r : ℕ) (V : Type) [Fintype V] (g : MvPolynomial (V ⊕ Fin r) F),
    Fintype.card V + r ≤ m → Computes g m → g.totalDegree ≤ m →
      ∃ θ : u.vars m → MvPolynomial V F,
        (∀ v, (∃ i, θ v = X i) ∨ ∃ c, θ v = C c) ∧
        aeval θ (u.poly m) = bitSum g

theorem computes_projection {V W R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a)
    {q : MvPolynomial V R} {s : ℕ} (hq : Computes q s) : Computes (aeval θ q) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hq
  refine ⟨fun i => aeval θ (l i), ?_, o, ho, congrArg (aeval θ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
  · rcases hθ v with ⟨w, hw⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨w, by simp [h, hw]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [h, ha]⟩)
  · exact Or.inr (Or.inl ⟨a, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [h]⟩))

theorem sum_degree_le {J V R : Type} [CommSemiring R]
    (s : Finset J) (p : J → MvPolynomial V R) (D : ℕ)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ D) :
    (∑ i ∈ s, p i).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h i (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem projection_degree_le {V W F : Type} [Field F] (θ : V → MvPolynomial W F)
    (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a) (p : MvPolynomial V F) :
    (aeval θ p).totalDegree ≤ p.totalDegree := by
  classical
  have oneBound (v : V) : (θ v).totalDegree ≤ 1 := by
    rcases hθ v with ⟨w, h⟩ | ⟨a, h⟩ <;> simp [h]
  have powBound (v : V) (k : ℕ) : ((θ v)^k).totalDegree ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ih (oneBound v))
  have prodBound (d : V →₀ ℕ) (s : Finset V) :
      (∏ i ∈ s, θ i ^ d i).totalDegree ≤ ∑ i ∈ s, d i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (powBound i _) ih)
  have hexp : aeval θ p = ∑ d ∈ p.support, aeval θ (monomial d (p.coeff d)) := by
    calc
      _ = aeval θ (∑ d ∈ p.support, monomial d (p.coeff d)) := congrArg (aeval θ) p.as_sum
      _ = _ := map_sum _ _ _
  rw [hexp]
  apply sum_degree_le
  intro d hd
  rw [aeval_monomial]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  change (C (p.coeff d) : MvPolynomial W F).totalDegree +
    (∏ v ∈ d.support, θ v ^ d v).totalDegree ≤ p.totalDegree
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (prodBound d d.support).trans (le_totalDegree hd)

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R} {s b : ℕ}
    (hs : Computes p s) (hb : s ≤ b) : Computes p b := by
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  refine ⟨fun i => if i < s then l i else C 0, ?_, k, hk.trans_le hb, by simp [hk, hout]⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
    · exact Or.inl ⟨v, by simp [hi, h]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [hi, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hi]⟩)

theorem reindex_budget (a b : ℕ) : ∃ c : ℕ, ∀ n, (n ^ a + a) ^ b + b ≤ n ^ c + c := by
  let c := (a + 1) * b + ((1 + a) ^ b + b)
  refine ⟨c, fun n => ?_⟩
  by_cases hsmall : n ≤ 1
  · have h : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hsmall a
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right h a) b) b).trans
      (by dsimp [c]; omega)
  · have hn : 2 ≤ n := by omega
    have hdom (j : ℕ) : j ≤ n ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hp : 0 < n ^ j := pow_pos (by omega) _
        nlinarith [Nat.mul_le_mul_left (n ^ j) hn]
    have hm : n ^ a + a ≤ n ^ (a + 1) := by
      rw [pow_succ]
      nlinarith [hdom a, Nat.mul_le_mul_left (n ^ a) hn]
    calc
      _ ≤ (n ^ (a + 1)) ^ b + b := Nat.add_le_add_right (Nat.pow_le_pow_left hm b) b
      _ ≤ n ^ c + c := by
        rw [← pow_mul]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by dsimp [c]; omega))
          (by dsimp [c]; omega)

theorem budget_mono_exp {a b : ℕ} (hab : a ≤ b) (n : ℕ) : n ^ a + a ≤ n ^ b + b := by
  cases n with
  | zero => cases a <;> cases b <;> simp_all <;> omega
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hab) hab

theorem collapse_of_covers {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VP F) : VP F = VNP F := by
  obtain ⟨b, hb⟩ := hu
  apply Set.Subset.antisymm (vp_subset_vnp F)
  rintro f ⟨r, g, ⟨a, ha⟩, hsum⟩
  obtain ⟨c, hc⟩ := reindex_budget a b
  refine ⟨max a c, fun n => ?_⟩
  let m := n ^ a + a
  obtain ⟨hv, hd, hs⟩ := ha n
  change Fintype.card (f.vars n ⊕ Fin (r n)) ≤ m at hv
  simp only [Fintype.card_sum, Fintype.card_fin] at hv
  obtain ⟨θ, hθ, hg⟩ := hcovers m (r n) (f.vars n) (g n) hv hs hd
  have he : aeval θ (u.poly m) = f.poly n := hg.trans (hsum n).symm
  obtain ⟨_, hud, hus⟩ := hb m
  have hsize : m ^ b + b ≤ n ^ (max a c) + max a c :=
    (hc n).trans (budget_mono_exp (le_max_right a c) n)
  refine ⟨(show Fintype.card (f.vars n) ≤ m by omega).trans
    (budget_mono_exp (le_max_left a c) n), ?_, ?_⟩
  · rw [← he]
    exact (projection_degree_le θ hθ _).trans (hud.trans hsize)
  · rw [← he]
    exact computes_pad (computes_projection θ hθ hus) hsize

theorem covers_vp_iff_eq {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VNP F) : u ∈ VP F ↔ VP F = VNP F := by
  constructor
  · exact collapse_of_covers hcovers
  · intro he
    rw [he]
    exact hu

theorem covers_strict_iff {F : Type} [Field F] {u : Family F}
    (hcovers : CoversSums u) (hu : u ∈ VNP F) : VP F ⊂ VNP F ↔ u ∉ VP F := by
  constructor
  · intro h hv
    have he := collapse_of_covers hcovers hv
    exact h.2 (by rw [he])
  · intro h
    exact ⟨vp_subset_vnp F, fun hsub => h (hsub hu)⟩

end UniversalVerifier
```
