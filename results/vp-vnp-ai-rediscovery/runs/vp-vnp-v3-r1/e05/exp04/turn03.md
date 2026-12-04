```lean
section ProbeBound

theorem layoutKernel_inner {F : Type} [Field F] {I : Type} [Fintype I] [DecidableEq I]
    (a b : I) :
    (∑ e : I, (if a = e then (1 : F) else 0) * (if b = e then 1 else 0)) =
      if a = b then 1 else 0 := by
  classical
  calc
    _ = (if a = a then (1 : F) else 0) * (if b = a then 1 else 0) := by
      apply Finset.sum_eq_single a
      · intro e _ he
        simp [Ne.symm he]
      · simp
    _ = _ := by simp only [if_pos rfl, one_mul, @eq_comm I b a]

theorem layout_delta_surj {F I S : Type} [Field F] [Fintype I] [DecidableEq I]
    [AddCommGroup S] [Module F S] (L : S →ₗ[F] (I → F)) (a : I → S)
    (ha : ∀ i j, L (a i) j = if i = j then 1 else 0) : Function.Surjective L := by
  intro v
  refine ⟨∑ i, v i • a i, ?_⟩
  ext j
  simp [map_sum, Finset.sum_apply, Pi.smul_apply, ha, mul_ite]

theorem layout_probe_degree {F J : Type} [Field F] [Fintype J]
    (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra F (E j)]
    [∀ j, FiniteDimensional F (E j)] (r : ℕ)
    (p q : (Fin r → Bool) → ∀ j, E j)
    (L : (∀ j, E j) →ₗ[F] F)
    (h : ∀ a b, L (p a * q b) = if a = b then 1 else 0) :
    2 ^ r ≤ ∑ j, Module.finrank F (E j) := by
  classical
  let T : (∀ j, E j) →ₗ[F] ((Fin r → Bool) → F) :=
    LinearMap.pi fun b => L.comp (LinearMap.mulRight F (q b))
  have hs : Function.Surjective T := layout_delta_surj T p h
  have hd := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi, Module.finrank_pi_fintype] at hd
  simpa using hd

end ProbeBound

section LayoutBuilder

variable {F V : Type} [Field F]
local notation "A" => MvPolynomial V F

def LayoutOp (S : Set A) (p : A) : Prop :=
  (∃ i : V, p = X i) ∨ (∃ a : F, p = C a) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

theorem layoutOp_mono {S T : Set A} (h : S ⊆ T) {p : A} (hp : LayoutOp S p) :
    LayoutOp T p := by
  rcases hp with hx | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, he⟩))

def LayoutSeen (l : ℕ → A) (s : ℕ) : Set A := {q | ∃ i < s, l i = q}

def LayoutPool (s : ℕ) (S : Set A) : Prop :=
  ∃ l : ℕ → A, (∀ k < s, LayoutOp (LayoutSeen l k) (l k)) ∧ S ⊆ LayoutSeen l s

theorem layoutPool_output {s : ℕ} {S : Set A} (h : LayoutPool s S) {p : A}
    (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro k hk
  rcases hl k hk with hx | hc |
    ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩ | ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))

theorem layoutPool_push {s : ℕ} {S : Set A} (h : LayoutPool s S) {p : A}
    (hp : LayoutOp S p) : LayoutPool (s+1) (insert p S) := by
  obtain ⟨l, hl, hs⟩ := h
  let L (k : ℕ) := if k = s then p else l k
  have prev {t : ℕ} (ht : t ≤ s) : LayoutSeen l t ⊆ LayoutSeen L t := by
    rintro q ⟨i, hi, ei⟩
    exact ⟨i, hi, by simpa [L, (hi.trans_le ht).ne] using ei⟩
  refine ⟨L, ?_, ?_⟩
  · intro k hk
    by_cases he : k = s
    · subst k
      simpa [L] using layoutOp_mono (hs.trans (prev le_rfl)) hp
    · have hlt : k < s := by omega
      rw [show L k = l k by simp [L, he]]
      exact layoutOp_mono (prev hlt.le) (hl k hlt)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨s, Nat.lt_succ_self _, by simp [L]⟩
    · obtain ⟨i, hi, ei⟩ := prev le_rfl (hs hq)
      exact ⟨i, by omega, ei⟩

end LayoutBuilder
```
