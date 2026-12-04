```lean
def triSrc {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) (i : Fin n) : S :=
  (Fin.cons a p : Fin (n + 1) → S) i.castSucc

def triLast {S : Type*} {n : ℕ} (a : S) (p : Fin n → S) : S :=
  (Fin.cons a p : Fin (n + 1) → S) (Fin.last n)

theorem triSrc_cons_zero {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) :
    triSrc a (Fin.cons b p) 0 = a := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) 0 = a
  simp

theorem triSrc_cons_succ {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) (i : Fin n) :
    triSrc a (Fin.cons b p) i.succ = triSrc b p i := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) i.castSucc.succ = _
  rw [Fin.cons_succ]
  rfl

theorem triLast_cons {S : Type*} {n : ℕ} (a b : S) (p : Fin n → S) :
    triLast a (Fin.cons b p) = triLast b p := by
  change (Fin.cons a (Fin.cons b p) : Fin (n + 2) → S) (Fin.last n).succ = _
  rw [Fin.cons_succ]
  rfl

theorem tri_sum_cons {S R : Type*} [Fintype S] [AddCommMonoid R] {n : ℕ}
    (g : (Fin (n + 1) → S) → R) :
    (∑ p, g p) = ∑ b : S, ∑ p : Fin n → S, g (Fin.cons b p) := by
  classical
  let E : (S × (Fin n → S)) ≃ (Fin (n + 1) → S) :=
    { toFun := fun q => Fin.cons q.1 q.2
      invFun := fun p => (p 0, fun i => p i.succ)
      left_inv := by rintro ⟨b, p⟩; simp
      right_inv := by
        intro p
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  calc
    _ = ∑ q : S × (Fin n → S), g (E q) := (Equiv.sum_comp E g).symm
    _ = _ := by rw [Fintype.sum_prod_type]; rfl

theorem tri_walk_expansion {S R : Type*} [Fintype S] [DecidableEq S] [CommSemiring R]
    {n : ℕ} (A : Fin n → Matrix S S R) (a b : S) :
    (List.ofFn A).prod a b =
      ∑ p : Fin n → S, (∏ i, A i (triSrc a p i) (p i)) *
        (if triLast a p = b then 1 else 0) := by
  classical
  induction n generalizing a b with
  | zero => simp [triLast, Matrix.one_apply]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    conv_rhs => rw [tri_sum_cons]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro p _
    rw [Fin.prod_univ_succ]
    simp only [triSrc_cons_zero, triSrc_cons_succ, triLast_cons, Fin.cons_zero,
      Fin.cons_succ, mul_assoc]

noncomputable def triFactor {S R : Type*} [CommSemiring R] {r : ℕ}
    (A : Fin r → Fin r → Matrix S S R) (e : Fin r → Bool) (i : Fin r) :
    Matrix S S R := fun s t => ∑ k, if e k then A i k s t else 0

def triPathMatrix {S R : Type*} {r : ℕ} (A : Fin r → Fin r → Matrix S S R)
    (a : S) (p : Fin r → S) : Matrix (Fin r) (Fin r) R :=
  fun i k => A i k (triSrc a p i) (p i)

theorem tri_walk_contract {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    {r : ℕ} (hD : ∀ M : Matrix (Fin r) (Fin r) R,
      (∑ e : Fin r → Bool, ∏ i, ∑ k, if e k then M i k else 0) = M.det)
    (A : Fin r → Fin r → Matrix S S R) (a b : S) :
    (∑ e : Fin r → Bool, (List.ofFn (triFactor A e)).prod a b) =
      ∑ p : Fin r → S with triLast a p = b, (triPathMatrix A a p).det := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ p : Fin r → S,
          (∏ i, ∑ k, if e k then triPathMatrix A a p i k else 0) *
          (if triLast a p = b then 1 else 0) :=
      Finset.sum_congr rfl fun e _ => tri_walk_expansion (triFactor A e) a b
    _ = ∑ p : Fin r → S, ∑ e : Fin r → Bool,
          (∏ i, ∑ k, if e k then triPathMatrix A a p i k else 0) *
          (if triLast a p = b then 1 else 0) := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : triLast a p = b
      · simp only [if_pos h, mul_one, hD]
      · simp [h]

def triChanges {S : Type*} [DecidableEq S] {n : ℕ} (a : S) (p : Fin n → S) :
    Finset (Fin n × S) :=
  (Finset.univ.filter (fun i => p i ≠ triSrc a p i)).image (fun i => (i, p i))

theorem tri_mem_changes {S : Type*} [DecidableEq S] {n : ℕ}
    (a : S) (p : Fin n → S) (i : Fin n) (s : S) :
    (i, s) ∈ triChanges a p ↔ p i ≠ triSrc a p i ∧ p i = s := by
  classical
  constructor
  · intro hm
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
    have hji : j = i := congrArg Prod.fst he
    subst j
    exact ⟨(Finset.mem_filter.mp hj).2, congrArg Prod.snd he⟩
  · rintro ⟨hn, rfl⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩, rfl⟩

theorem tri_changes_injective {S : Type*} [DecidableEq S] {n : ℕ} (a : S) :
    Function.Injective (triChanges (n := n) a) := by
  intro p q h
  have H (k : Fin (n + 1)) :
      (Fin.cons a p : Fin (n + 1) → S) k = (Fin.cons a q : Fin (n + 1) → S) k := by
    induction k using Fin.induction with
    | zero => simp
    | succ i ih =>
      change triSrc a p i = triSrc a q i at ih
      simp only [Fin.cons_succ]
      by_cases hp : p i = triSrc a p i
      · by_cases hq : q i = triSrc a q i
        · exact hp.trans (ih.trans hq.symm)
        · have hm := (tri_mem_changes a q i (q i)).mpr ⟨hq, rfl⟩
          rw [← h] at hm
          exact ((tri_mem_changes a p i (q i)).mp hm).2
      · have hm := (tri_mem_changes a p i (p i)).mpr ⟨hp, rfl⟩
        rw [h] at hm
        exact ((tri_mem_changes a q i (p i)).mp hm).2.symm
  funext i
  simpa only [Fin.cons_succ] using H i.succ

theorem tri_encode_small {α : Type*} (u : Finset α) {K : ℕ} (h : u.card ≤ K) :
    ∃ g : Fin K → Option α, ∀ x, x ∈ u ↔ ∃ i, g i = some x := by
  classical
  let E := Fintype.equivFin ↥u
  have hu : Fintype.card ↥u ≤ K := by simpa using h
  let g (i : Fin K) : Option α :=
    if hi : i.val < Fintype.card ↥u then some ((E.symm ⟨i.val, hi⟩ : ↥u) : α) else none
  refine ⟨g, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    let z := E ⟨x, hx⟩
    refine ⟨⟨z.val, z.isLt.trans_le hu⟩, ?_⟩
    dsimp only [g]
    rw [dif_pos z.isLt]
    change some ((E.symm (E ⟨x, hx⟩) : ↥u) : α) = some x
    rw [E.symm_apply_apply]
  · rintro ⟨i, hi⟩
    dsimp only [g] at hi
    split at hi
    · rename_i hlt
      exact (Option.some.inj hi) ▸ (E.symm ⟨i.val, hlt⟩).property
    · contradiction

open Classical in
theorem tri_small_graph_count {P α : Type*} [Fintype P] [Fintype α]
    (G : P → Finset α) (hinj : Function.Injective G) (K : ℕ) :
    (Finset.univ.filter (fun p => (G p).card ≤ K)).card ≤ (Fintype.card α + 1) ^ K := by
  classical
  let U := Finset.univ.filter (fun p => (G p).card ≤ K)
  have get (p : ↥U) := tri_encode_small (G p.val) ((Finset.mem_filter.mp p.property).2)
  let C (p : ↥U) : Fin K → Option α := (get p).choose
  have hc : Function.Injective C := by
    intro x y h
    apply Subtype.ext
    apply hinj
    ext z
    rw [(get x).choose_spec z, (get y).choose_spec z]
    change (∃ i, C x i = some z) ↔ ∃ i, C y i = some z
    rw [h]
  calc
    U.card = Fintype.card ↥U := (Fintype.card_coe U).symm
    _ ≤ _ := Fintype.card_le_of_injective C hc
    _ = _ := by simp

theorem tri_few_paths_card {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (a : S) (K : ℕ) :
    (Finset.univ.filter (fun p : Fin r → S => (triChanges a p).card ≤ K)).card ≤
      (r * Fintype.card S + 1) ^ K := by
  simpa using tri_small_graph_count (triChanges (n := r) a) (tri_changes_injective a) K

def triPaths {S : Type*} [Fintype S] [DecidableEq S] (r : ℕ) (a b : S) (K : ℕ) :
    Finset (Fin r → S) :=
  Finset.univ.filter (fun p => triLast a p = b ∧ (triChanges a p).card ≤ K)

theorem tri_paths_bound {S : Type*} [Fintype S] [DecidableEq S] {r : ℕ} (a b : S) (K : ℕ) :
    (triPaths r a b K).card ≤ (r * Fintype.card S + 1) ^ K := by
  apply le_trans (Finset.card_le_card ?_) (tri_few_paths_card a K)
  exact fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩

theorem tri_walk_contract_few {S R : Type*} [Fintype S] [DecidableEq S] [CommRing R]
    {r : ℕ} (hD : ∀ M : Matrix (Fin r) (Fin r) R,
      (∑ e : Fin r → Bool, ∏ i, ∑ k, if e k then M i k else 0) = M.det)
    (A : Fin r → Fin r → Matrix S S R) (a b : S) (K : ℕ)
    (hK : ∀ p : Fin r → S, triLast a p = b → K < (triChanges a p).card →
      ∃ i, ∀ k, A i k (triSrc a p i) (p i) = 0) :
    (∑ e : Fin r → Bool, (List.ofFn (triFactor A e)).prod a b) =
      ∑ p ∈ triPaths r a b K, (triPathMatrix A a p).det := by
  classical
  rw [tri_walk_contract hD]
  symm
  apply Finset.sum_subset
  · exact fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
  · intro p hp hnot
    have he := (Finset.mem_filter.mp hp).2
    have hlt : K < (triChanges a p).card := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, h⟩)
    obtain ⟨i, hi⟩ := hK p he hlt
    exact Matrix.det_eq_zero_of_row_eq_zero i hi

private def triGate {V F : Type} [CommSemiring F] (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem triGate_at {V F : Type} [CommSemiring F] {l L : ℕ → MvPolynomial V F}
    {k : ℕ} (h : triGate l k) (t : ℕ → ℕ) (ht : StrictMono t)
    (he : ∀ i ≤ k, L (t i) = l i) : triGate L (t k) := by
  rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, (he k le_rfl).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (he k le_rfl).trans hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t i, ht hi, t j, ht hj, by
      rw [he k le_rfl, he i hi.le, he j hj.le, ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t i, ht hi, t j, ht hj, by
      rw [he k le_rfl, he i hi.le, he j hj.le, hm]⟩))

theorem tri_computes_mono {V F : Type} [CommSemiring F] {f : MvPolynomial V F} {s t : ℕ}
    (hf : Computes f s) (hst : s ≤ t) : Computes f t := by
  obtain ⟨l, hl, k, hk, ho⟩ := hf
  let L (i : ℕ) := if i < s then l i else C 0
  refine ⟨L, ?_, k, hk.trans_le hst, by simpa [L, hk] using ho⟩
  intro j _
  by_cases hj : j < s
  · exact triGate_at (hl j hj) id (fun _ _ h => h) (fun i hi => by simp [L, hi.trans_lt hj])
  · exact Or.inr (Or.inl ⟨0, by simp [L, hj]⟩)

theorem tri_computes_add {V F : Type} [CommSemiring F] {f g : MvPolynomial V F} {s t : ℕ}
    (hf : Computes f s) (hg : Computes g t) : Computes (f + g) (s + t + 1) := by
  obtain ⟨l, hl, i, hi, ho⟩ := hf
  obtain ⟨m, hm, j, hj, hp⟩ := hg
  let L (k : ℕ) := if k < s then l k else if k < s + t then m (k-s) else f + g
  have h1 (k : ℕ) (hk : k < s) : L k = l k := by simp [L, hk]
  have h2 (k : ℕ) (hk : k < t) : L (s + k) = m k := by
    simp [L, Nat.not_lt_of_ge (Nat.le_add_right s k), Nat.add_lt_add_left hk s]
  have ho' : L (s+t) = f + g := by simp [L, Nat.not_lt_of_ge (Nat.le_add_right s t)]
  refine ⟨L, ?_, s+t, by omega, ho'⟩
  intro k hk
  by_cases hk1 : k < s
  · exact triGate_at (hl k hk1) id (fun _ _ h => h) (fun i hi => h1 i (hi.trans_lt hk1))
  by_cases hk2 : k < s + t
  · have hk' : s + (k-s) = k := by omega
    rw [← hk']
    exact triGate_at (hm (k-s) (by omega)) (fun d => s+d)
      (fun _ _ h => Nat.add_lt_add_left h s) (fun d hd => h2 d (by omega))
  · have hk' : k = s+t := by omega
    subst k
    exact Or.inr (Or.inr (Or.inl ⟨i, by omega, s+j, by omega, by rw [ho', h1 i hi, h2 j hj, ho, hp]⟩))

theorem tri_computes_finset_sum {V F I : Type} [CommSemiring F] (u : Finset I)
    (g : I → MvPolynomial V F) (D : ℕ) (h : ∀ i ∈ u, Computes (g i) D) :
    Computes (∑ i ∈ u, g i) (1 + u.card * (D+1)) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun _ => C 0, fun _ _ => Or.inr (Or.inl ⟨0, rfl⟩), 0, by decide, by simp⟩
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h' := tri_computes_add (h i (Finset.mem_insert_self i u))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    convert h' using 1 <;> ring
```
