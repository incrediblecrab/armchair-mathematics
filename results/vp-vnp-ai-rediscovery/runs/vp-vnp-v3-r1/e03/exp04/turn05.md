```lean
noncomputable section

section
variable {F E V I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

def polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    MvPolynomial V F := ∑ m ∈ p.support, monomial m (b.coord i (p.coeff m))

theorem coeff_polyCoord (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E)
    (m : V →₀ ℕ) : (polyCoord b i p).coeff m = b.coord i (p.coeff m) := by
  classical
  by_cases hm : m ∈ p.support
  · simp [polyCoord, coeff_monomial, hm]
  · have h0 : p.coeff m = 0 := by simpa only [mem_support_iff, not_not] using hm
    simp [polyCoord, coeff_monomial, hm, h0]

def assembleCoords (b : Module.Basis I F E) (u : I → MvPolynomial V F) :
    MvPolynomial V E := ∑ i, C (b i) * map (algebraMap F E) (u i)

theorem assemble_polyCoord (b : Module.Basis I F E) (p : MvPolynomial V E) :
    assembleCoords b (fun i => polyCoord b i p) = p := by
  classical
  apply MvPolynomial.ext
  intro m
  simpa [assembleCoords, coeff_sum, coeff_C_mul, coeff_map, coeff_polyCoord,
    Module.Basis.coord_apply, Algebra.smul_def, mul_comm] using b.sum_repr (p.coeff m)

theorem polyCoord_assemble (b : Module.Basis I F E) (u : I → MvPolynomial V F) (i : I) :
    polyCoord b i (assembleCoords b u) = u i := by
  classical
  apply MvPolynomial.ext
  intro m
  rw [coeff_polyCoord]
  simp only [assembleCoords, coeff_sum, coeff_C_mul, coeff_map]
  have h (j : I) : b j * algebraMap F E ((u j).coeff m) = (u j).coeff m • b j := by
    rw [Algebra.smul_def, mul_comm]
  simp [h, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

theorem polyCoord_sum (b : Module.Basis I F E) (i : I) {J : Type} (t : Finset J)
    (p : J → MvPolynomial V E) :
    polyCoord b i (∑ j ∈ t, p j) = ∑ j ∈ t, polyCoord b i (p j) := by
  apply MvPolynomial.ext
  intro m
  simp [coeff_polyCoord]

def bitEval {K W : Type} [Field K] {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (W ⊕ Fin r) K →ₐ[K] MvPolynomial W K :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

theorem bitEval_map (r : ℕ) (e : Fin r → Bool)
    (p : MvPolynomial (V ⊕ Fin r) F) :
    bitEval e (map (algebraMap F E) p) = map (algebraMap F E) (bitEval e p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [bitEval]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with v | j
    · simp [bitEval] at hp ⊢
      rw [hp]
    · cases h : e j <;> simp [bitEval, h] at hp ⊢ <;> exact hp

theorem polyCoord_bitSum (b : Module.Basis I F E) (i : I) (r : ℕ)
    (p : MvPolynomial (V ⊕ Fin r) E) :
    polyCoord b i (∑ e : Fin r → Bool, bitEval e p) =
      ∑ e : Fin r → Bool, bitEval e (polyCoord b i p) := by
  rw [polyCoord_sum]
  apply Finset.sum_congr rfl
  intro e _
  have he : bitEval e p = assembleCoords b (fun j => bitEval e (polyCoord b j p)) := by
    conv_lhs => rw [← assemble_polyCoord b p]
    simp only [assembleCoords, map_sum, map_mul, bitEval_map]
    simp [bitEval]
  rw [he, polyCoord_assemble]

theorem degree_le_of_support_incl {A B W : Type} [CommSemiring A] [CommSemiring B]
    {p : MvPolynomial W A} {q : MvPolynomial W B} (h : p.support ⊆ q.support) :
    p.totalDegree ≤ q.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono h

theorem totalDegree_polyCoord_le (b : Module.Basis I F E) (i : I) (p : MvPolynomial V E) :
    (polyCoord b i p).totalDegree ≤ p.totalDegree := by
  apply degree_le_of_support_incl
  intro m hm
  rw [mem_support_iff, coeff_polyCoord] at hm
  rw [mem_support_iff]
  exact fun h => hm (by rw [h, map_zero])

theorem degree_of_coordinates (b : Module.Basis I F E) (p : MvPolynomial V E) (s : ℕ)
    (h : ∀ i, (polyCoord b i p).totalDegree ≤ s) : p.totalDegree ≤ s := by
  apply Finset.sup_le
  intro m hm
  have hex : ∃ i, (b.repr (p.coeff m)) i ≠ 0 := by
    by_contra! hz
    have hh := b.sum_repr (p.coeff m)
    simp [hz] at hh
    exact mem_support_iff.mp hm hh.symm
  obtain ⟨i, hi⟩ := hex
  apply le_trans _ (h i)
  apply le_totalDegree
  simpa [mem_support_iff, coeff_polyCoord, Module.Basis.coord_apply] using hi

theorem map_degree_exact (p : MvPolynomial V F) :
    (map (algebraMap F E) p).totalDegree = p.totalDegree := by
  have h : (map (algebraMap F E) p).support = p.support := by
    ext m
    simp [mem_support_iff, coeff_map]
  unfold MvPolynomial.totalDegree
  rw [h]

theorem computes_map_fwd {p : MvPolynomial V F} {s : ℕ} (hp : Computes p s) :
    Computes (map (algebraMap F E) p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let φ := map (algebraMap F E) (σ := V)
  refine ⟨fun i => φ (l i), ?_, k, hk, congrArg φ hout⟩
  intro t ht
  rcases hl t ht with ⟨v,h⟩ | ⟨z,h⟩ | ⟨j,hj,k,hk,h⟩ | ⟨j,hj,k,hk,h⟩
  · exact Or.inl ⟨v, by simp [φ,h]⟩
  · exact Or.inr (Or.inl ⟨_, by simp [φ,h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j,hj,k,hk,by simp [φ,h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j,hj,k,hk,by simp [φ,h]⟩))

end

theorem budget_pad {V R : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, k, hk, he⟩ := hp
  refine ⟨fun j => if j<s then l j else C 0, ?_, k, hk.trans_le hst, by simpa [hk] using he⟩
  intro j hj
  by_cases h : j < s
  · simp only [if_pos h]
    rcases hl j h with hv | hz | ⟨i,hi,k,hk,hp⟩ | ⟨i,hi,k,hk,hp⟩
    · exact Or.inl hv
    · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl ⟨i,hi,k,hk,by simpa [hi.trans h,hk.trans h] using hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i,hi,k,hk,by simpa [hi.trans h,hk.trans h] using hp⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [h]⟩)

theorem budget_exponent_mono (n : ℕ) {a b : ℕ} (hab : a ≤ b) :
    n^a+a ≤ n^b+b := by
  cases n with
  | zero =>
    cases a <;> cases b <;> simp_all <;> omega
  | succ n => exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) hab) hab

theorem absorb_budget (a K : ℕ) : ∃ A : ℕ, ∀ n : ℕ, (n^a+a+1)*K ≤ n^A+A := by
  let A := a+K+(a+2)*K
  refine ⟨A, fun n => ?_⟩
  by_cases hn : n ≤ 1
  · have h : n^a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
    have H : (n^a+a+1)*K ≤ (a+2)*K := Nat.mul_le_mul_right _ (by omega)
    dsimp [A]
    omega
  · have hpow (m : ℕ) : m ≤ n^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have hpos : 0 < n^m := pow_pos (by omega) _
        nlinarith
    calc
      _ = n^a*K + (a+1)*K := by ring
      _ ≤ n^a*n^K + A := Nat.add_le_add (Nat.mul_le_mul_left _ (hpow K)) (by dsimp [A]; nlinarith)
      _ ≤ _ := by rw [← pow_add]; exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)) _

theorem vp_of_linear_budget {K : Type} [Field K] (f : Family K) (a M : ℕ)
    (h : ∀ n, let s := (n^a+a+1)*M
              Fintype.card (f.vars n) ≤ s ∧ (f.poly n).totalDegree ≤ s ∧ Computes (f.poly n) s) :
    f ∈ VP K := by
  obtain ⟨A,hA⟩ := absorb_budget a M
  refine ⟨A, fun n => ?_⟩
  obtain ⟨hv,hd,hc⟩ := h n
  exact ⟨hv.trans (hA n), hd.trans (hA n), budget_pad hc (hA n)⟩

section Families
variable {F E I : Type} [Field F] [Field E] [Algebra F E] [Fintype I]

def changeFieldFam (E : Type) [Field E] [Algebra F E] (f : Family F) : Family E :=
  { vars := f.vars, poly := fun n => map (algebraMap F E) (f.poly n) }

def coordinateFam (b : Module.Basis I F E) (i : I) (f : Family E) : Family F :=
  { vars := f.vars, poly := fun n => polyCoord b i (f.poly n) }

theorem changeField_vp {f : Family F} (h : f ∈ VP F) : changeFieldFam E f ∈ VP E := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun n => ?_⟩
  obtain ⟨hv,hd,hc⟩ := ha n
  exact ⟨hv, (map_degree_exact _).le.trans hd, computes_map_fwd hc⟩

theorem changeField_vnp {f : Family F} (h : f ∈ VNP F) : changeFieldFam E f ∈ VNP E := by
  obtain ⟨r,g,hg,he⟩ := h
  refine ⟨r, fun n => map (algebraMap F E) (g n), changeField_vp hg, fun n => ?_⟩
  change map _ (f.poly n) = ∑ e, bitEval e (map _ (g n))
  rw [he n, map_sum]
  simp only [bitEval_map, bitEval]

theorem enlargement (s M : ℕ) (hM : 1 ≤ M) : s ≤ (s+1)*M := by nlinarith

theorem finite_extension_reduction [Nonempty I] (b : Module.Basis I F E)
    (M : ℕ) (hM : 1 ≤ M)
    (coords : ∀ {V : Type} {p : MvPolynomial V E} {s : ℕ}, Computes p s →
      ∀ i, Computes (polyCoord b i p) ((s+1)*M))
    (desc : ∀ {V : Type} {p : MvPolynomial V F} {s : ℕ},
      Computes (map (algebraMap F E) p) s → Computes p ((s+1)*M))
    (assem : ∀ {V : Type} {p : MvPolynomial V E} {s : ℕ},
      (∀ i, Computes (polyCoord b i p) s) → Computes p ((s+1)*M)) :
    VP E = VNP E ↔ VP F = VNP F := by
  classical
  have cvp {f : Family E} (h : f ∈ VP E) (i : I) : coordinateFam b i f ∈ VP F := by
    obtain ⟨a,ha⟩ := h
    apply vp_of_linear_budget _ a M
    intro n
    obtain ⟨hv,hd,hc⟩ := ha n
    have H := enlargement (n^a+a) M hM
    exact ⟨hv.trans H, (totalDegree_polyCoord_le _ _ _).trans (hd.trans H), coords hc i⟩
  have cvnp {f : Family E} (h : f ∈ VNP E) (i : I) : coordinateFam b i f ∈ VNP F := by
    obtain ⟨r,g,hg,he⟩ := h
    refine ⟨r,fun n => polyCoord b i (g n), cvp hg i,fun n => ?_⟩
    change polyCoord b i (f.poly n) = _
    rw [he n]
    exact polyCoord_bitSum b i (r n) (g n)
  constructor
  · intro eqE
    apply Set.Subset.antisymm (vp_subset_vnp F)
    intro f hf
    have h := changeField_vnp (E := E) hf
    rw [← eqE] at h
    obtain ⟨a,ha⟩ := h
    apply vp_of_linear_budget _ a M
    intro n
    obtain ⟨hv,hd,hc⟩ := ha n
    have H := enlargement (n^a+a) M hM
    change (map (algebraMap F E) (f.poly n)).totalDegree ≤ _ at hd
    rw [map_degree_exact] at hd
    exact ⟨hv.trans H,hd.trans H,desc hc⟩
  · intro eqF
    apply Set.Subset.antisymm (vp_subset_vnp E)
    intro f hf
    have H (i : I) : coordinateFam b i f ∈ VP F := eqF.symm ▸ cvnp hf i
    choose a ha using H
    let A := Finset.univ.sup a
    apply vp_of_linear_budget _ A M
    intro n
    let s := n^A+A
    have hab (i : I) : n^(a i)+a i ≤ s :=
      budget_exponent_mono n (Finset.le_sup (f := a) (Finset.mem_univ i))
    have hsm := enlargement s M hM
    let i₀ := Classical.arbitrary I
    have hv := (ha i₀ n).1
    refine ⟨(hv.trans (hab i₀)).trans hsm, (degree_of_coordinates b _ s ?_).trans hsm, assem ?_⟩
    · intro i
      exact (ha i n).2.1.trans (hab i)
    · intro i
      exact budget_pad (ha i n).2.2 (hab i)
end Families
end
```
