```lean
open scoped Polynomial

theorem chart_reflect_of_residue_kernel
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (u : R) (d f : A)
    (hker : RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) ≤
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])) :
    ∀ a : A, b d ∣ b a → d ∣ a := by
  let I : Ideal A := Ideal.span {d}
  have hle : Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X]) ≤
      Ideal.comap (Polynomial.evalRingHom f) I := by
    apply Ideal.span_le.mpr
    intro g hg
    change g.eval f ∈ I
    rcases Set.mem_insert_iff.mp hg with h | h
    · subst g
      rw [Polynomial.eval_C]
      exact Ideal.subset_span (Set.mem_singleton d)
    · obtain rfl := Set.mem_singleton_iff.mp h
      simp
  intro a ha
  have hm : Polynomial.C a ∈ RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) := by
    change Ideal.Quotient.mk _ (Polynomial.eval₂ b.toRingHom u (Polynomial.C a)) = 0
    rw [Polynomial.eval₂_C]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ha)
  have he := hle (hker hm)
  change (Polynomial.C a).eval f ∈ I at he
  rw [Polynomial.eval_C] at he
  exact Ideal.mem_span_singleton.mp he

theorem chart_repair_graph
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (d f : A) (u y : R)
    (hn : b d ≠ 0) (hu : u - b f = b d * y)
    (hres : ∀ s : A, b d ∣ b s → d ∣ s) (r : R)
    (hr : b d * r ∈ (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)).range) :
    r ∈ (Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _)).range := by
  let E (v : R) := Polynomial.eval₂AlgHom b v (fun _ => Commute.all _ _)
  let S := (E y).range
  have eC (v : R) (a : A) : E v (Polynomial.C a) = b a := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  have eX (v : R) : E v Polynomial.X = v := by simp [E, Polynomial.eval₂AlgHom_apply]
  have hc (a : A) : b a ∈ S := ⟨Polynomial.C a, eC y a⟩
  have hy : y ∈ S := ⟨Polynomial.X, eX y⟩
  have hU : u ∈ S := by
    rw [show u = b f + b d * y by linear_combination hu]
    exact S.add_mem (hc f) (S.mul_mem (hc d) hy)
  have old (p : A[X]) : E u p ∈ S := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, eC, eX]
      exact S.mul_mem (hc a) (S.pow_mem hU n)
  obtain ⟨s, q, h⟩ := (Problem.chart_graph_division b d f u y hn hu hres r).mp hr
  rw [h]
  exact S.add_mem (hc s) (S.mul_mem hy (old q))

theorem chart_repair_from_exact_kernel
    {k A R : Type*} [CommRing k] [CommRing A] [CommRing R] [IsDomain R]
    [Algebra k A] [Algebra k R]
    (b : A →ₐ[k] R) (u : R) (d f : A) (hn : b d ≠ 0)
    (hker : RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp
      (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _))) =
      Ideal.span ({Polynomial.C d, Polynomial.X - Polynomial.C f} : Set A[X])) :
    ∃ y : R, u - b f = b d * y ∧
      ∀ r : R, b d * r ∈ (Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)).range →
        r ∈ (Polynomial.eval₂AlgHom b y (fun _ => Commute.all _ _)).range := by
  let E := Polynomial.eval₂AlgHom b u (fun _ => Commute.all _ _)
  have hm : Polynomial.X - Polynomial.C f ∈
      RingHom.ker ((Ideal.Quotient.mkₐ k (Ideal.span {b d})).comp E) :=
    hker ▸ Ideal.subset_span (by simp)
  change Ideal.Quotient.mk (Ideal.span {b d}) (E (Polynomial.X - Polynomial.C f)) = 0 at hm
  have he : E (Polynomial.X - Polynomial.C f) = u - b f := by
    simp [E, Polynomial.eval₂AlgHom_apply]
  rw [he] at hm
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
  exact ⟨y, hy, chart_repair_graph b d f u y hn hy
    (chart_reflect_of_residue_kernel b u d f hker.le)⟩
```
