```lean
open scoped Classical

noncomputable def walkVisits {I K : Type} [Fintype K] (v : K → I) : I →₀ ℕ :=
  ∑ k, Finsupp.single (v k) 1

theorem walkVisits_apply {I K : Type} [Fintype K] (v : K → I) (i : I) :
    walkVisits v i = ∑ k, if v k = i then 1 else 0 := by
  classical
  unfold walkVisits
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih, Finsupp.single_apply]

theorem walkVisits_eq_iff {I : Type} [Fintype I] (v : I → I) :
    walkVisits v = walkVisits (id : I → I) ↔ Function.Surjective v := by
  classical
  constructor
  · intro h i
    by_contra hn
    have hi (k : I) : v k ≠ i := fun hk => hn ⟨k, hk⟩
    have he := congrArg (fun d : I →₀ ℕ => d i) h
    simp [walkVisits_apply, hi] at he
  · intro h
    let e := Equiv.ofBijective v (Finite.surjective_iff_bijective.mp h)
    exact e.sum_comp (fun i : I => Finsupp.single i (1 : ℕ))

theorem walk_mark_monomial {I K A : Type} [Fintype K] [CommSemiring A] (v : K → I) :
    (∏ k, (X (v k) : MvPolynomial I A)) = monomial (walkVisits v) 1 := by
  classical
  unfold walkVisits
  induction (Finset.univ : Finset K) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, ih]
    change monomial (Finsupp.single (v k) 1) (1 : A) * _ = _
    rw [MvPolynomial.monomial_mul_monomial, one_mul]

theorem walk_mark_coeff {I A : Type} [Fintype I] [CommSemiring A] (v : I → I) (a : A) :
    (C a * ∏ k, (X (v k) : MvPolynomial I A)).coeff (walkVisits (id : I → I)) =
      if Function.Surjective v then a else 0 := by
  classical
  simp only [walk_mark_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.coeff_monomial, walkVisits_eq_iff]

theorem walk_sum_perm {I A : Type} [Fintype I] [AddCommMonoid A] (f : (I → I) → A) :
    (∑ v : I → I, if Function.Surjective v then f v else 0) =
      ∑ σ : Equiv.Perm I, f σ := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_bij'
    (fun v hv => Equiv.ofBijective v (Finite.surjective_iff_bijective.mp (Finset.mem_filter.mp hv).2))
    (fun σ _ => (σ : I → I))
    (fun _ _ => Finset.mem_univ _)
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩)
    (fun _ _ => rfl)
    (fun _ _ => Equiv.ext (fun _ => rfl))
    (fun _ _ => rfl)

theorem walk_coeff_eq_perm {I A : Type} [Fintype I] [CommSemiring A] (f : (I → I) → A) :
    (∑ v : I → I, C (f v) * ∏ k, (X (v k) : MvPolynomial I A)).coeff
      (walkVisits (id : I → I)) = ∑ σ : Equiv.Perm I, f σ := by
  classical
  rw [MvPolynomial.coeff_sum]
  simp_rw [walk_mark_coeff]
  exact walk_sum_perm f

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

theorem walkBuild_gate {S : Set Poly} {p : Poly} (h : WalkGate S p) : WalkBuild 1 S p :=
  fun _ _ ht hs => ht.push (walkGate_mono hs h)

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
  have out := last.thin (Set.insert_subset_insert z
    ((Set.subset_insert p T).trans (Set.subset_insert q (insert p T))))
  simpa only [Nat.add_assoc] using out

end Stock
```
