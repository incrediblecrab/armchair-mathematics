```lean
namespace CountableScalarReflection

open MvPolynomial

variable {F : Type} [Field F]

private abbrev Word (m : ℕ) (A : Type) :=
  Σ t : Finset (Fin m →₀ ℕ), (t → A)

private noncomputable def wordVal {m : ℕ} {A : Type} (v : A → F) (w : Word m A) :
    MvPolynomial (Fin m) F := by
  classical
  exact ∑ j ∈ w.1, if hj : j ∈ w.1 then monomial j (v (w.2 ⟨j, hj⟩)) else 0

private noncomputable def chosenLines {V : Type} (p : MvPolynomial V F) (s : ℕ) :
    ℕ → MvPolynomial V F := by
  classical
  exact if h : Computes p s then Classical.choose h else fun _ => 0

private abbrev Query (A : Type) := Σ m : ℕ, Word m A × ℕ × ℕ

private abbrev Instruction (A : Type) :=
  A ⊕ ((A × A) ⊕ ((A × A) ⊕ (A ⊕ (A ⊕ Query A))))

private noncomputable def nextValue (S : Set F) : Instruction S → F
  | .inl x => x.val
  | .inr (.inl xy) => xy.1.val + xy.2.val
  | .inr (.inr (.inl xy)) => xy.1.val * xy.2.val
  | .inr (.inr (.inr (.inl x))) => -x.val
  | .inr (.inr (.inr (.inr (.inl x)))) => x.val⁻¹
  | .inr (.inr (.inr (.inr (.inr r)))) =>
    (chosenLines (wordVal (fun x : S => x.val) r.2.1) r.2.2.1 r.2.2.2).coeff 0

private noncomputable def stage (F : Type) [Field F] : ℕ → Set F
  | 0 => {0, 1}
  | n + 1 => Set.range (nextValue (stage F n))

private theorem stageMono (F : Type) [Field F] : Monotone (stage F) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact ⟨.inl ⟨x, hx⟩, rfl⟩

private theorem stageCountable (F : Type) [Field F] (n : ℕ) : (stage F n).Countable := by
  classical
  induction n with
  | zero => exact ((Set.finite_singleton (1 : F)).insert 0).countable
  | succ n ih =>
    haveI : Countable (stage F n) := by
      first | exact ih | exact ih.to_subtype | letI := ih.toEncodable; infer_instance
    exact Set.countable_range (nextValue (stage F n))

private noncomputable def hull (F : Type) [Field F] : Subfield F where
  carrier := ⋃ n, stage F n
  zero_mem' := Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  one_mem' := Set.mem_iUnion.mpr ⟨0, by simp [stage]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hx' := stageMono F (Nat.le_max_left m n) hm
    have hy' := stageMono F (Nat.le_max_right m n) hn
    exact Set.mem_iUnion.mpr ⟨max m n + 1, ⟨.inr (.inl (⟨x, hx'⟩, ⟨y, hy'⟩)), rfl⟩⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hx' := stageMono F (Nat.le_max_left m n) hm
    have hy' := stageMono F (Nat.le_max_right m n) hn
    exact Set.mem_iUnion.mpr
      ⟨max m n + 1, ⟨.inr (.inr (.inl (⟨x, hx'⟩, ⟨y, hy'⟩))), rfl⟩⟩
  neg_mem' := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, ⟨.inr (.inr (.inr (.inl ⟨x, hn⟩))), rfl⟩⟩
  inv_mem' := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, ⟨.inr (.inr (.inr (.inr (.inl ⟨x, hn⟩)))), rfl⟩⟩

private theorem hullCountable (F : Type) [Field F] : Countable (hull F) := by
  have h : (⋃ n, stage F n).Countable := Set.countable_iUnion (stageCountable F)
  change Countable ↥(⋃ n, stage F n)
  first | exact h | exact h.to_subtype | letI := h.toEncodable; infer_instance

private theorem presentation (F : Type) [Field F] {m : ℕ}
    (p : MvPolynomial (Fin m) (hull F)) :
    ∃ n (w : Word m (stage F n)),
      wordVal (fun x : stage F n => x.val) w = MvPolynomial.map (hull F).subtype p := by
  classical
  have common (t : Finset (Fin m →₀ ℕ)) :
      ∃ n, ∀ j ∈ t, (p.coeff j).val ∈ stage F n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert j t _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp
        (show (p.coeff j).val ∈ ⋃ i, stage F i from (p.coeff j).property)
      refine ⟨max k n, ?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact stageMono F (Nat.le_max_left _ _) hk
      · exact stageMono F (Nat.le_max_right _ _) (hn l hl)
  obtain ⟨n, hn⟩ := common p.support
  let w : Word m (stage F n) :=
    ⟨p.support, fun j => ⟨(p.coeff j.val).val, hn j.val j.property⟩⟩
  refine ⟨n, w, ?_⟩
  calc
    _ = MvPolynomial.map (hull F).subtype
        (∑ j ∈ p.support, monomial j (p.coeff j)) := by
          unfold wordVal
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp [w, hj, MvPolynomial.map_monomial]
    _ = _ := congrArg (MvPolynomial.map (hull F).subtype) p.as_sum.symm

private theorem reflectFin (F : Type) [Field F] {m s : ℕ}
    (p : MvPolynomial (Fin m) (hull F))
    (hc : Computes (MvPolynomial.map (hull F).subtype p) s) : Computes p s := by
  classical
  let φ := MvPolynomial.map (σ := Fin m) (hull F).subtype
  let t := Classical.choose hc
  obtain ⟨hl, out, ho, he⟩ :
      (∀ k < s, (∃ v, t k = X v) ∨ (∃ a, t k = C a) ∨
        (∃ i < k, ∃ j < k, t k = t i + t j) ∨
        (∃ i < k, ∃ j < k, t k = t i * t j)) ∧ ∃ k < s, t k = φ p :=
    Classical.choose_spec hc
  obtain ⟨n, w, hw⟩ := presentation F p
  have constants (k : ℕ) : (t k).coeff 0 ∈ hull F := by
    have hm : (chosenLines (wordVal (fun x : stage F n => x.val) w) s k).coeff 0 ∈
        stage F (n + 1) :=
      ⟨.inr (.inr (.inr (.inr (.inr ⟨m, w, s, k⟩)))), rfl⟩
    exact Set.mem_iUnion.mpr ⟨n + 1, by
      simpa only [hw, chosenLines, dif_pos hc, t] using hm⟩
  have inj : Function.Injective φ := by
    intro x y h
    apply MvPolynomial.ext
    intro j
    apply Subtype.ext
    simpa only [φ, MvPolynomial.coeff_map] using
      congrArg (fun q : MvPolynomial (Fin m) F => q.coeff j) h
  have inImage (k : ℕ) (hk : k < s) : ∃ q, φ q = t k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases hl k hk with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
      · exact ⟨X v, by simp [φ, h]⟩
      · have ha : a ∈ hull F := by simpa [h] using constants k
        exact ⟨C (⟨a, ha⟩ : hull F), by simp [φ, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans hk)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans hk)
        exact ⟨x + y, by rw [map_add, hx, hy, h]⟩
      · obtain ⟨x, hx⟩ := ih i hi (hi.trans hk)
        obtain ⟨y, hy⟩ := ih j hj (hj.trans hk)
        exact ⟨x * y, by rw [map_mul, hx, hy, h]⟩
  let u (k : ℕ) := if hk : k < s then Classical.choose (inImage k hk) else 0
  have hu (k : ℕ) (hk : k < s) : φ (u k) = t k := by
    simpa only [u, dif_pos hk] using Classical.choose_spec (inImage k hk)
  refine ⟨u, ?_, out, ho, inj ((hu out ho).trans he)⟩
  intro k hk
  rcases hl k hk with ⟨v, h⟩ | ⟨a, h⟩ | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl ⟨v, inj ((hu k hk).trans (h.trans (by simp [φ])))⟩
  · have ha : a ∈ hull F := by simpa [h] using constants k
    exact Or.inr (Or.inl ⟨⟨a, ha⟩, inj ((hu k hk).trans (h.trans (by simp [φ])))⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, inj ?_⟩))
    simpa only [map_add, hu k hk, hu i (hi.trans hk), hu j (hj.trans hk)] using h
  · refine Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, inj ?_⟩))
    simpa only [map_mul, hu k hk, hu i (hi.trans hk), hu j (hj.trans hk)] using h

private theorem reflectCircuit (F : Type) [Field F] {V : Type} [Fintype V]
    (p : MvPolynomial V (hull F)) {s : ℕ}
    (hc : Computes (MvPolynomial.map (hull F).subtype p) s) : Computes p s := by
  classical
  let e := Fintype.equivFin V
  have comm (q : MvPolynomial V (hull F)) :
      rename e (MvPolynomial.map (hull F).subtype q) =
        MvPolynomial.map (hull F).subtype (rename e q) := by
    induction q using MvPolynomial.induction_on <;> simp_all
  have back (q : MvPolynomial V (hull F)) : rename e.symm (rename e q) = q := by
    induction q using MvPolynomial.induction_on <;> simp_all
  have h₁ := computes_rename e hc
  rw [comm] at h₁
  have h₂ := computes_rename e.symm (reflectFin F _ h₁)
  rwa [back] at h₂

variable {K L : Type} [Field K] [Field L]

private theorem degreeMap {V : Type} (φ : K →+* L) (p : MvPolynomial V K) :
    (MvPolynomial.map φ p).totalDegree = p.totalDegree := by
  have hs : (MvPolynomial.map φ p).support = p.support := by
    ext m
    change m ∈ (MvPolynomial.map φ p).coeff.support ↔ m ∈ p.coeff.support
    simp only [Finsupp.mem_support_iff, MvPolynomial.coeff_map]
    constructor
    · intro h he
      exact h (by rw [he, map_zero])
    · intro h he
      exact h (φ.injective (he.trans (map_zero φ).symm))
  unfold MvPolynomial.totalDegree
  rw [hs]

private theorem mapCircuit {V : Type} (φ : K →+* L) {p : MvPolynomial V K} {s : ℕ}
    (h : Computes p s) : Computes (MvPolynomial.map φ p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := h
  let ψ := MvPolynomial.map (σ := V) φ
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ hout⟩
  intro t ht
  rcases hl t ht with ⟨v, e⟩ | ⟨a, e⟩ | ⟨i, hi, j, hj, e⟩ | ⟨i, hi, j, hj, e⟩
  · exact Or.inl ⟨v, by simp [ψ, e]⟩
  · exact Or.inr (Or.inl ⟨φ a, by simp [ψ, e]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [e]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [e]⟩))

private noncomputable def liftFamily (φ : K →+* L) (f : Family K) : Family L where
  vars := f.vars
  fin := f.fin
  poly n := MvPolynomial.map φ (f.poly n)

private theorem liftVP (φ : K →+* L) (f : Family K) (h : f ∈ VP K) :
    liftFamily φ f ∈ VP L := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, (degreeMap φ _).le.trans hd, mapCircuit φ hc⟩

private theorem mapBits {V : Type} {r : ℕ} (φ : K →+* L) (e : Fin r → Bool)
    (g : MvPolynomial (V ⊕ Fin r) K) :
    MvPolynomial.map φ
        (aeval (Sum.elim (X : V → MvPolynomial V K) fun i => if e i then 1 else 0) g) =
      aeval (Sum.elim (X : V → MvPolynomial V L) fun i => if e i then 1 else 0)
        (MvPolynomial.map φ g) := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    cases v with
    | inl v => simp
    | inr i => cases he : e i <;> simp [he]

private theorem hullCollapse (F : Type) [Field F] (h : VP F = VNP F) :
    VP (hull F) = VNP (hull F) := by
  classical
  apply Set.Subset.antisymm (vp_subset_vnp _)
  intro f hf
  let φ := (hull F).subtype
  obtain ⟨r, g, hg, he⟩ := hf
  have hfl : liftFamily φ f ∈ VNP F := by
    refine ⟨r, fun n => MvPolynomial.map φ (g n), ?_, ?_⟩
    · exact liftVP φ ({vars := fun n => f.vars n ⊕ Fin (r n), poly := g} : Family (hull F)) hg
    · intro n
      change MvPolynomial.map φ (f.poly n) = _
      rw [he n, map_sum]
      exact Finset.sum_congr rfl fun e _ => mapBits φ e (g n)
  rw [← h] at hfl
  obtain ⟨a, ha⟩ := hfl
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv, hd, hc⟩ := ha n
  exact ⟨hv, (degreeMap φ (f.poly n)).symm.le.trans hd, reflectCircuit F _ hc⟩

/-- If there is a counterexample field, there is a countable one. -/
theorem notP_iff_countable_collapse :
    ¬ P ↔ ∃ (K : Type) (_ : Field K), Countable K ∧ VP K = VNP K := by
  constructor
  · intro hn
    obtain ⟨F, inst, hF⟩ := notP_iff_field_eq.mp hn
    letI : Field F := inst
    exact ⟨hull F, inferInstance, hullCountable F, hullCollapse F hF⟩
  · rintro ⟨F, inst, _, hF⟩
    exact notP_iff_field_eq.mpr ⟨F, inst, hF⟩

end CountableScalarReflection
```
