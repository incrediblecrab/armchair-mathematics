```lean
namespace WireCost

variable {V : Type}
abbrev Poly (V : Type) := MvPolynomial V (ZMod 2)

inductive Gate (S : Set (Poly V)) : Poly V → Prop where
  | var (v : V) : Gate S (X v)
  | const (a : ZMod 2) : Gate S (C a)
  | add {p q} : p ∈ S → q ∈ S → Gate S (p + q)
  | mul {p q} : p ∈ S → q ∈ S → Gate S (p * q)

theorem Gate.mono {S T : Set (Poly V)} (hst : S ⊆ T) {p} (h : Gate S p) :
    Gate T p := by
  cases h with
  | var v => exact .var v
  | const a => exact .const a
  | add hp hq => exact .add (hst hp) (hst hq)
  | mul hp hq => exact .mul (hst hp) (hst hq)

def seen (l : ℕ → Poly V) (n : ℕ) : Set (Poly V) :=
  {p | ∃ j < n, l j = p}

def Pool (n : ℕ) (S : Set (Poly V)) : Prop :=
  ∃ l : ℕ → Poly V, (∀ i < n, Gate (seen l i) (l i)) ∧ S ⊆ seen l n

theorem Pool.shrink {n} {S T : Set (Poly V)} (h : Pool n S) (ht : T ⊆ S) :
    Pool n T := by
  obtain ⟨l, hl, hs⟩ := h
  exact ⟨l, hl, ht.trans hs⟩

theorem Pool.append {n} {S : Set (Poly V)} {p} (h : Pool n S) (hg : Gate S p) :
    Pool (n+1) (insert p S) := by
  classical
  obtain ⟨l, hl, hs⟩ := h
  let l' : ℕ → Poly V := fun j => if j < n then l j else p
  have keep (i : ℕ) (hi : i ≤ n) : seen l i ⊆ seen l' i := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨j, hj, if_pos (hj.trans_le hi)⟩
  refine ⟨l', ?_, ?_⟩
  · intro j hj
    by_cases hjn : j < n
    · simpa only [l', if_pos hjn] using (hl j hjn).mono (keep j hjn.le)
    · have he : j = n := by omega
      subst j
      simpa only [l', lt_irrefl, if_false] using hg.mono (hs.trans (keep n le_rfl))
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨n, by omega, if_neg (Nat.lt_irrefl _)⟩
    · obtain ⟨j, hj, hjq⟩ := keep n le_rfl (hs hq)
      exact ⟨j, by omega, hjq⟩

theorem Pool.pad {s t} {S : Set (Poly V)} (h : Pool s S) (hle : s ≤ t) :
    Pool t S := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    exact (ih.append (.const 0)).shrink (Set.subset_insert _ _)

theorem Pool.computes {n} {S : Set (Poly V)} (h : Pool n S) {p} (hp : p ∈ S) :
    Computes p n := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro i hi
  generalize he : l i = q at *
  have hg : Gate (seen l i) q := he ▸ hl i hi
  cases hg with
  | var v => exact Or.inl ⟨v, rfl⟩
  | const a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | add ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, rfl⟩))
  | mul ha hb =>
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, rfl⟩))

def Build (cost : ℕ) (S T : Set (Poly V)) : Prop :=
  ∀ (n : ℕ) (B : Set (Poly V)), S ⊆ B → Pool n B → Pool (n+cost) (B ∪ T)

theorem Build.cheap {S T : Set (Poly V)} (ht : T ⊆ S) : Build 0 S T := by
  intro n B hB hn
  exact hn.shrink (Set.union_subset (fun _ hx => hx) (ht.trans hB))

theorem Build.gate {S : Set (Poly V)} {p} (hg : Gate S p) :
    Build 1 S {p} := by
  intro n B hB hn
  apply (hn.append (hg.mono hB)).shrink
  rintro q (hq | hq)
  · exact Set.mem_insert_of_mem _ hq
  · exact Set.mem_insert_iff.mpr (Or.inl hq)

theorem Build.adjust {s t} {S T S' T' : Set (Poly V)} (h : Build s S T)
    (hc : s ≤ t) (hs : S ⊆ S') (ht : T' ⊆ T) : Build t S' T' := by
  intro n B hB hn
  exact ((h n B (hs.trans hB) hn).shrink (Set.union_subset_union_right B ht)).pad
    (Nat.add_le_add_left hc n)

theorem Build.seq {a b} {S T U : Set (Poly V)} (h : Build a S T)
    (g : Build b (S ∪ T) U) : Build (a+b) S (T ∪ U) := by
  intro n B hB hn
  simpa only [Nat.add_assoc, Set.union_assoc] using
    g (n+a) (B ∪ T) (Set.union_subset_union_left T hB) (h n B hB hn)

theorem Build.both {a b} {S T U : Set (Poly V)} (h : Build a S T)
    (g : Build b S U) : Build (a+b) S (T ∪ U) :=
  h.seq (g.adjust le_rfl Set.subset_union_left (fun _ hx => hx))

theorem Build.bin {a b} {S : Set (Poly V)} {p q z : Poly V}
    (h : Build a S {p}) (g : Build b S {q})
    (op : ∀ B : Set (Poly V), p ∈ B → q ∈ B → Gate B z) :
    Build (a+b+1) S {z} := by
  have hh := h.both g
  have hpq : Gate (S ∪ ({p} ∪ {q})) z :=
    op _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  exact (hh.seq (Build.gate hpq)).adjust le_rfl (fun _ hx => hx) Set.subset_union_right

theorem Build.collect {I : Type} {S : Set (Poly V)} (t : Finset I)
    (p : I → Poly V) (c : ℕ) (h : ∀ i ∈ t, Build c S {p i}) :
    Build (t.card*c) S (p '' (↑t : Set I)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    apply Build.adjust (Build.cheap (S := S) (T := ∅) (by simp)) (by simp)
      (fun _ hx => hx)
    simp
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    apply (h₁.both h₂).adjust (by simp [hi, Nat.succ_mul, Nat.add_comm]) (fun _ hx => hx)
    rintro _ ⟨j, hj, rfl⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl rfl
    · exact Or.inr ⟨_, hj, rfl⟩

theorem Build.sum {I : Type} {S : Set (Poly V)} (t : Finset I)
    (p : I → Poly V) (c : ℕ) (h : ∀ i ∈ t, Build c S {p i}) :
    Build (1+t.card*(c+1)) S {∑ i ∈ t, p i} := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (Build.gate (Gate.const (V := V) (S := S) 0))
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hg := h₁.bin h₂ (fun _ hp hq => Gate.add hp hq)
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul]
    exact hg.adjust (by omega) (fun _ hx => hx) (fun _ hx => hx)

theorem Build.finish {n} {S : Set (Poly V)} (h : Build n ∅ S) {p} (hp : p ∈ S) :
    Computes p n := by
  have h0 : Pool 0 (∅ : Set (Poly V)) :=
    ⟨fun _ => 0, by simp, Set.empty_subset _⟩
  simpa using (h 0 ∅ (Set.empty_subset _) h0).computes (Or.inr hp)

end WireCost
```
