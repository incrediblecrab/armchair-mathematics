```lean
namespace DescBuild

variable {F V : Type} [Field F]
local notation "A" => MvPolynomial V F

def Have (l : ℕ → A) (m : ℕ) : Set A := {p | ∃ i < m, l i = p}

inductive Ready (S : Set A) : A → Prop where
  | var (v : V) : Ready S (X v)
  | scalar (a : F) : Ready S (C a)
  | add {p q : A} : p ∈ S → q ∈ S → Ready S (p + q)
  | mul {p q : A} : p ∈ S → q ∈ S → Ready S (p * q)

def Good (l : ℕ → A) (m : ℕ) : Prop :=
  ∀ i < m, Ready (Have l i) (l i)

theorem ready_mono {S T : Set A} (h : S ⊆ T) {p : A}
    (hp : Ready S p) : Ready T p := by
  cases hp with
  | var v => exact .var v
  | scalar a => exact .scalar a
  | add h₁ h₂ => exact .add (h h₁) (h h₂)
  | mul h₁ h₂ => exact .mul (h h₁) (h h₂)

theorem ready_iff {l : ℕ → A} {k : ℕ} {p : A} :
    Ready (Have l k) p ↔
      (∃ v : V, p = X v) ∨ (∃ a : F, p = C a) ∨
      (∃ i < k, ∃ j < k, p = l i + l j) ∨
      (∃ i < k, ∃ j < k, p = l i * l j) := by
  constructor
  · intro h
    cases h with
    | var v => exact Or.inl ⟨v, rfl⟩
    | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
    | add hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, (congrArg₂ (· + ·) ei ej).symm⟩))
    | mul hp hq =>
      obtain ⟨i, hi, ei⟩ := hp
      obtain ⟨j, hj, ej⟩ := hq
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, (congrArg₂ (· * ·) ei ej).symm⟩))
  · rintro (⟨v, rfl⟩ | ⟨a, rfl⟩ | ⟨i, hi, j, hj, rfl⟩ | ⟨i, hi, j, hj, rfl⟩)
    · exact .var v
    · exact .scalar a
    · exact .add ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    · exact .mul ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩

def extend (l : ℕ → A) (m : ℕ) (p : A) (i : ℕ) : A :=
  if i < m then l i else p

theorem have_extend (l : ℕ → A) (m : ℕ) (p : A) {i : ℕ} (hi : i ≤ m) :
    Have l i ⊆ Have (extend l m p) i := by
  rintro q ⟨j, hj, ej⟩
  exact ⟨j, hj, by simpa only [extend, if_pos (hj.trans_le hi)] using ej⟩

def Make (S T : Set A) (b : ℕ) : Prop :=
  ∀ (l : ℕ → A) (m : ℕ), Good l m → S ⊆ Have l m →
    ∃ (L : ℕ → A) (M : ℕ), M ≤ m + b ∧ Good L M ∧
      Have l m ⊆ Have L M ∧ T ⊆ Have L M

theorem make_known {S T : Set A} (h : T ⊆ S) : Make S T 0 := by
  intro l m hl hs
  exact ⟨l, m, by omega, hl, fun _ hx => hx, h.trans hs⟩

theorem make_mono {S S' T T' : Set A} {b b' : ℕ} (h : Make S T b)
    (hs : S ⊆ S') (ht : T' ⊆ T) (hb : b ≤ b') : Make S' T' b' := by
  intro l m hl hS
  obtain ⟨L, M, hM, hL, hold, hnew⟩ := h l m hl (hs.trans hS)
  exact ⟨L, M, by omega, hL, hold, ht.trans hnew⟩

theorem grow {S T : Set A} {b c : ℕ} (h : Make S T b) (hb : b ≤ c) :
    Make S T c := make_mono h Subset.rfl Subset.rfl hb

theorem make_then {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make T U c) : Make S U (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL ht
  exact ⟨L', M', by omega, hL', h₁.trans h₂, hu⟩

theorem make_join {S T U : Set A} {b c : ℕ}
    (h : Make S T b) (g : Make S U c) : Make S (T ∪ U) (b + c) := by
  intro l m hl hs
  obtain ⟨L, M, hM, hL, h₁, ht⟩ := h l m hl hs
  obtain ⟨L', M', hM', hL', h₂, hu⟩ := g L M hL (hs.trans h₁)
  exact ⟨L', M', by omega, hL', h₁.trans h₂, Set.union_subset (ht.trans h₂) hu⟩

theorem make_gate {S : Set A} {p : A} (hp : Ready S p) : Make S {p} 1 := by
  intro l m hl hs
  let L := extend l m p
  have hm : L m = p := by simp [L, extend]
  have hkeep : Have l m ⊆ Have L m := have_extend l m p le_rfl
  refine ⟨L, m + 1, le_rfl, ?_, ?_, ?_⟩
  · intro i hi
    by_cases him : i < m
    · have he : L i = l i := if_pos him
      rw [he]
      exact ready_mono (have_extend l m p him.le) (hl i him)
    · obtain rfl : i = m := by omega
      rw [hm]
      exact ready_mono (hs.trans hkeep) hp
  · intro q hq
    obtain ⟨j, hj, ej⟩ := hkeep hq
    exact ⟨j, by omega, ej⟩
  · rintro q hq
    have eqp : q = p := Set.mem_singleton_iff.mp hq
    exact ⟨m, by omega, hm.trans eqp.symm⟩

theorem finish {p : A} {b : ℕ} (h : Make ∅ {p} b) : Computes p b := by
  obtain ⟨l, m, hmb, hl, _, hp⟩ :=
    h (fun _ => 0) 0 (by intro i hi; omega) (Set.empty_subset _)
  obtain ⟨i, hi, ei⟩ := hp (Set.mem_singleton p)
  let L := extend l m (C 0)
  refine ⟨L, ?_, i, by omega, ?_⟩
  · intro j _
    apply ready_iff.mp
    by_cases hj : j < m
    · have he : L j = l j := if_pos hj
      rw [he]
      exact ready_mono (have_extend l m (C 0) hj.le) (hl j hj)
    · have he : L j = C 0 := if_neg hj
      rw [he]
      exact .scalar 0
  · simpa only [L, extend, if_pos hi] using ei

def vals {ι : Type} (I : Finset ι) (f : ι → A) : Set A :=
  {p | ∃ x ∈ I, f x = p}

theorem make_batch {ι : Type} (I : Finset ι) (f : ι → A) {S : Set A} {b : ℕ}
    (h : ∀ x ∈ I, Make S {f x} b) : Make S (vals I f) (I.card * b) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa [vals] using (make_known (Set.empty_subset S))
  | insert x I hx ih =>
    have H := make_join (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    apply make_mono H Subset.rfl _ (by rw [Finset.card_insert_of_notMem hx, Nat.add_mul]; omega)
    rintro p ⟨y, hy, rfl⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr ⟨y, hy, rfl⟩

theorem make_sum {ι : Type} (I : Finset ι) (f : ι → A) {S : Set A} {b : ℕ}
    (h : ∀ x ∈ I, Make S {f x} b) :
    Make S {∑ x ∈ I, f x} (1 + I.card * (b+1)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (make_gate (S := S) (Ready.scalar (0 : F)))
  | insert x I hx ih =>
    have H := make_join (h x (Finset.mem_insert_self _ _))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
    rw [Finset.sum_insert hx]
    apply grow (make_then H (make_gate (.add (Or.inl rfl) (Or.inr rfl))))
    rw [Finset.card_insert_of_notMem hx, Nat.add_mul]
    omega

def rect (d B : ℕ) := Finset.range (d+1) ×ˢ Finset.range (B+1)

def hist (u : ℕ → ℕ → ℕ → A) (m d B : ℕ) : Set A :=
  {p | ∃ i < m, ∃ k ≤ d, ∃ t ≤ B, u i k t = p}

theorem build_rows (u : ℕ → ℕ → ℕ → A) (s d B b : ℕ)
    (H : ∀ i < s, ∀ k ≤ d, ∀ t ≤ B, Make (hist u i d B) {u i k t} b) :
    Make ∅ (hist u s d B) (s * ((d+1)*(B+1)*b)) := by
  induction s with
  | zero =>
    simp only [Nat.zero_mul]
    apply make_known
    rintro p ⟨i, hi, _⟩
    omega
  | succ s ih =>
    have h₀ := ih fun i hi => H i (by omega)
    have h₁ := make_batch (rect d B) (fun kt => u s kt.1 kt.2)
      (S := hist u s d B) (b := b) (by
        intro kt hkt
        obtain ⟨hk, ht⟩ := Finset.mem_product.mp hkt
        exact H s (by omega) _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _
          (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
    have h₂ := make_then h₀ (make_join (make_known (Subset.rfl : hist u s d B ⊆ _)) h₁)
    apply make_mono h₂ Subset.rfl _ (by simp [rect, Nat.succ_mul])
    rintro p ⟨i, hi, k, hk, t, ht, rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
    · exact Or.inl ⟨i, hi, k, hk, t, ht, rfl⟩
    · exact Or.inr ⟨(k,t), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩

inductive Gate (V : Type) (i : ℕ) where
  | var (v : V)
  | scalar
  | plus (j h : Fin i)
  | times (j h : Fin i)

noncomputable def affine (a b : F) : Polynomial A :=
  Polynomial.C (C a) + Polynomial.C (C b) * Polynomial.X

noncomputable def next {i : ℕ} (a b : F) (g : Gate V i)
    (u : Fin i → ℕ → Polynomial A) : ℕ → Polynomial A
  | 0 => affine a b
  | n+1 =>
    match g with
    | .var v => if n = 0 then Polynomial.C (X v) else 0
    | .scalar => 0
    | .plus j h => u j (n+1) + u h (n+1)
    | .times j h => ∑ z ∈ Finset.range (n+2), u j z * u h (n+1-z)

theorem coeff_product {R : Type} [CommSemiring R] (p q : Polynomial R) (n : ℕ) :
    (p*q).coeff n = ∑ z ∈ Finset.range (n+1), p.coeff z * q.coeff (n-z) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ _ _

def cellCost (d B : ℕ) := 1 + (d+1)*(2+(B+1)*2)

theorem next_cell {i : ℕ} (a b : F) (g : Gate V i)
    (u : Fin i → ℕ → Polynomial A) (S : Set A) (d B k t : ℕ) (hk : k ≤ d) (ht : t ≤ B)
    (hu : ∀ j k, k ≤ d → ∀ t, t ≤ B → (u j k).coeff t ∈ S) :
    Make S {(next a b g u k).coeff t} (cellCost d B) := by
  have cheap {p : A} (hp : Ready S p) : Make S {p} (cellCost d B) :=
    grow (make_gate hp) (by unfold cellCost; omega)
  cases k with
  | zero =>
    apply cheap
    cases t with
    | zero => simpa [next, affine] using (Ready.scalar (S := S) a)
    | succ t =>
      cases t with
      | zero => simpa [next, affine] using (Ready.scalar (S := S) b)
      | succ t => simpa [next, affine, Polynomial.coeff_C] using (Ready.scalar (S := S) (0:F))
  | succ n =>
    cases g with
    | var v =>
      apply cheap
      cases n <;> cases t <;> simp [next, Polynomial.coeff_C] <;>
        first | exact .var v | simpa using (Ready.scalar (S := S) (0:F))
    | scalar =>
      apply cheap
      simpa [next] using (Ready.scalar (S := S) (0:F))
    | plus j h =>
      apply cheap
      simpa [next] using (Ready.add (hu j _ hk _ ht) (hu h _ hk _ ht))
    | times j h =>
      simp only [next, Polynomial.finset_sum_coeff, coeff_product]
      apply grow (make_sum _ _ (b := 1+(t+1)*2) ?_) ?_
      · intro z hz
        have hz' := Finset.mem_range.mp hz
        apply grow (make_sum _ _ (b := 1) ?_) (by simp)
        intro y hy
        have hy' := Finset.mem_range.mp hy
        exact make_gate (.mul (hu j z (by omega) y (by omega))
          (hu h _ (by omega) _ (by omega)))
      · simp only [Finset.card_range, cellCost]
        gcongr <;> omega

end DescBuild
```
