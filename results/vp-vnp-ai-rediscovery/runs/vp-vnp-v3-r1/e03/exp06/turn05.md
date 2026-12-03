```lean
open scoped Classical

noncomputable def walkDP {A I : Type} [CommSemiring A] [Fintype I]
    (x : I → I → A) (y : I → A) : ℕ → I → A
  | 0, j => y j
  | t+1, j => y j * ∑ i, walkDP x y t i * x i j

abbrev WalkPoly (R : Type) [CommSemiring R] (m : ℕ) :=
  MvPolynomial ((Fin m × Fin m) ⊕ Fin m) R

noncomputable def walkX {R : Type} [CommSemiring R] {m : ℕ} (i j : Fin m) : WalkPoly R m :=
  X (.inl (i,j))

noncomputable def walkY {R : Type} [CommSemiring R] {m : ℕ} (j : Fin m) : WalkPoly R m :=
  X (.inr j)

noncomputable def walkVerifier (R : Type) [CommRing R] (m t : ℕ) : WalkPoly R m :=
  (∏ i : Fin m, (C (2 : R) * walkY i + C (-1 : R))) *
    ∑ j, walkDP walkX walkY t j

section Stock
variable {R V : Type} [CommSemiring R]
local notation "Poly" => MvPolynomial V R

def WalkGate (S : Set Poly) (p : Poly) : Prop :=
  (∃ v, p = X v) ∨ (∃ c, p = C c) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

theorem walkGate_mono {S T : Set Poly} {p : Poly} (h : S ⊆ T) :
    WalkGate S p → WalkGate T p := by
  rintro (hx | hc | ⟨a, ha, b, hb, e⟩ | ⟨a, ha, b, hb, e⟩)
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, e⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, e⟩))

inductive WalkStock : ℕ → Set Poly → Prop
  | empty : WalkStock 0 ∅
  | push {n S p} : WalkStock n S → WalkGate S p → WalkStock (n+1) (insert p S)
  | thin {n} {S T : Set Poly} : WalkStock n S → T ⊆ S → WalkStock n T

def walkBefore (l : ℕ → Poly) (n : ℕ) : Set Poly := {p | ∃ k < n, l k = p}

theorem walkStock_sound {n : ℕ} {S : Set Poly} (h : WalkStock n S) :
    ∃ l : ℕ → Poly, (∀ k < n, WalkGate (walkBefore l k) (l k)) ∧ S ⊆ walkBefore l n := by
  induction h with
  | empty => exact ⟨fun _ => 0, by simp, Set.empty_subset _⟩
  | thin _ ht ih =>
    obtain ⟨l, hl, hs⟩ := ih
    exact ⟨l, hl, ht.trans hs⟩
  | @push n S p _ hg ih =>
    obtain ⟨l, hl, hs⟩ := ih
    let l' := Function.update l n p
    have old {k : ℕ} (hk : k ≤ n) : walkBefore l k ⊆ walkBefore l' k := by
      rintro q ⟨i, hi, he⟩
      exact ⟨i, hi, by simpa [l', Function.update_of_ne (show i ≠ n by omega)] using he⟩
    refine ⟨l', ?_, ?_⟩
    · intro k hk
      by_cases he : k = n
      · subst k
        simpa [l'] using walkGate_mono (hs.trans (old (le_refl n))) hg
      · have hk' : k < n := by omega
        simpa [l', Function.update_of_ne he] using walkGate_mono (old hk'.le) (hl k hk')
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨n, by omega, by simp [l']⟩
      · obtain ⟨k, hk, he⟩ := old (le_refl n) (hs hq)
        exact ⟨k, by omega, he⟩

theorem walkStock_computes {n s : ℕ} {S : Set Poly} {p : Poly}
    (h : WalkStock n S) (hp : p ∈ S) (hn : n ≤ s) : Computes p s := by
  obtain ⟨l, hl, hs⟩ := walkStock_sound h
  let L : ℕ → Poly := fun k => if k < n then l k else C 0
  obtain ⟨k, hk, he⟩ := hs hp
  refine ⟨L, ?_, k, by omega, by simpa [L, hk] using he⟩
  intro t _
  by_cases ht : t < n
  · rcases hl t ht with hx | hc | ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, e⟩ |
        ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, e⟩
    · exact Or.inl (by simpa [L, ht] using hx)
    · exact Or.inr (Or.inl (by simpa [L, ht] using hc))
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [L, ht, hi.trans ht, hj.trans ht, ei, ej] using e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [L, ht, hi.trans ht, hj.trans ht, ei, ej] using e⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [L, ht]⟩)

def WalkBuild (c : ℕ) (S : Set Poly) (p : Poly) : Prop :=
  ∀ {n T}, WalkStock n T → S ⊆ T → WalkStock (n+c) (insert p T)

theorem walkBuild_gate {S : Set Poly} {p : Poly} (h : WalkGate S p) : WalkBuild 1 S p := by
  intro n T ht hs
  exact ht.push (walkGate_mono hs h)

theorem walkBuild_mem {S : Set Poly} {p : Poly} (hp : p ∈ S) : WalkBuild 0 S p := by
  intro n T ht hs
  exact ht.thin (Set.insert_subset (hs hp) (Set.Subset.rfl))

theorem walkBuild_bin {a b : ℕ} {S : Set Poly} {p q z : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) (hz : WalkGate {p,q} z) :
    WalkBuild (a+b+1) S z := by
  intro n T ht hs
  have u := hp ht hs
  have v := hq u (hs.trans (Set.subset_insert p T))
  have hz' : ({p,q} : Set Poly) ⊆ insert q (insert p T) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
    tauto
  have last := v.push (walkGate_mono hz' hz)
  have out : WalkStock (n+a+b+1) (insert z T) := last.thin (by
    intro w hw
    simp only [Set.mem_insert_iff] at hw ⊢
    tauto)
  simpa only [Nat.add_assoc] using out

theorem walkBuild_X {S : Set Poly} (v : V) : WalkBuild 1 S (X v) :=
  walkBuild_gate (Or.inl ⟨v,rfl⟩)

theorem walkBuild_C {S : Set Poly} (c : R) : WalkBuild 1 S (C c) :=
  walkBuild_gate (Or.inr (Or.inl ⟨c,rfl⟩))

theorem walkBuild_add {a b : ℕ} {S : Set Poly} {p q : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) : WalkBuild (a+b+1) S (p+q) :=
  walkBuild_bin hp hq (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl⟩)))

theorem walkBuild_mul {a b : ℕ} {S : Set Poly} {p q : Poly}
    (hp : WalkBuild a S p) (hq : WalkBuild b S q) : WalkBuild (a+b+1) S (p*q) :=
  walkBuild_bin hp hq (Or.inr (Or.inr (Or.inr ⟨p, by simp, q, by simp, rfl⟩)))

theorem walkBuild_sum {I : Type} {S : Set Poly} {c : ℕ} {f : I → Poly}
    (h : ∀ i, WalkBuild c S (f i)) (s : Finset I) :
    WalkBuild (1+s.card*(c+1)) S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (walkBuild_C (S := S) (0 : R))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    convert walkBuild_add (h i) ih using 1 <;> omega

theorem walkBuild_prod {I : Type} {S : Set Poly} {c : ℕ} {f : I → Poly}
    (h : ∀ i, WalkBuild c S (f i)) (s : Finset I) :
    WalkBuild (1+s.card*(c+1)) S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (walkBuild_C (S := S) (1 : R))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    convert walkBuild_mul (h i) ih using 1 <;> omega

theorem walkBuild_range {I : Type} [Fintype I] {S : Set Poly} {n c : ℕ} {f : I → Poly}
    (h : ∀ i, WalkBuild c S (f i)) (hS : WalkStock n S) :
    WalkStock (n+Fintype.card I*c) (Set.range f) := by
  classical
  have allStates (s : Finset I) : ∃ U : Set Poly, WalkStock (n+s.card*c) U ∧
      S ⊆ U ∧ ∀ i ∈ s, f i ∈ U := by
    induction s using Finset.induction_on with
    | empty => exact ⟨S, by simpa using hS, Set.Subset.rfl, by simp⟩
    | insert i s hi ih =>
      obtain ⟨U, hu, hsu, hf⟩ := ih
      refine ⟨insert (f i) U, ?_, hsu.trans (Set.subset_insert _ _), ?_⟩
      · simpa only [Finset.card_insert_of_notMem hi, Nat.succ_mul, Nat.add_assoc] using
          h i hu hsu
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hf j hj)
  obtain ⟨U, hu, _, hf⟩ := allStates Finset.univ
  exact hu.thin (by rintro _ ⟨i,rfl⟩; exact hf i (Finset.mem_univ _))

end Stock

theorem walkRow_stock (R : Type) [CommSemiring R] (m t : ℕ) :
    WalkStock (m+t*(m*(3*m+3)))
      (Set.range (walkDP (walkX (R:=R) (m:=m)) walkY t)) := by
  induction t with
  | zero =>
    have hb (j : Fin m) : WalkBuild 1 ∅ (walkY (R:=R) j) := walkBuild_X _
    simpa [walkDP] using walkBuild_range hb WalkStock.empty
  | succ t ih =>
    let S := Set.range (walkDP (walkX (R:=R) (m:=m)) walkY t)
    have cell (j : Fin m) : WalkBuild (3*m+3) S
        (walkDP (walkX (R:=R)) walkY (t+1) j) := by
      have term (i : Fin m) : WalkBuild 2 S
          (walkDP (walkX (R:=R)) walkY t i * walkX i j) :=
        walkBuild_mul (walkBuild_mem (Set.mem_range_self i)) (walkBuild_X _)
      have hy : WalkBuild 1 S (walkY (R:=R) j) := walkBuild_X _
      have res := walkBuild_mul hy (walkBuild_sum term Finset.univ)
      convert res using 1 <;> simp [walkDP] <;> ring
    simpa [Nat.succ_mul, Nat.add_assoc] using walkBuild_range cell ih

theorem walkVerifier_computes (R : Type) [CommRing R] (m t s : ℕ)
    (hs : m+t*(m*(3*m+3))+(7*m+3) ≤ s) : Computes (walkVerifier R m t) s := by
  let S := Set.range (walkDP (walkX (R:=R) (m:=m)) walkY t)
  have val (i : Fin m) : WalkBuild 0 S (walkDP (walkX (R:=R)) walkY t i) :=
    walkBuild_mem (Set.mem_range_self i)
  have wt (i : Fin m) : WalkBuild 5 S (C (2:R) * walkY i + C (-1:R)) :=
    walkBuild_add (walkBuild_mul (walkBuild_C _) (walkBuild_X _)) (walkBuild_C _)
  have hb := walkBuild_mul (walkBuild_prod wt Finset.univ) (walkBuild_sum val Finset.univ)
  have h := hb (walkRow_stock R m t) Set.Subset.rfl
  apply walkStock_computes h (Set.mem_insert _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at *
  omega
```
