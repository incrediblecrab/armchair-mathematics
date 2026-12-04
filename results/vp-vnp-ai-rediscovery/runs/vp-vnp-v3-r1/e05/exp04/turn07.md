```lean
section TensorLayout

variable {F V : Type} [Field F]
local notation "A" => MvPolynomial V F

def CutSeen (l : ℕ → A) (s : ℕ) : Set A := {q | ∃ i < s, l i = q}

def CutOp (S : Set A) (p : A) : Prop :=
  (∃ i : V, p = X i) ∨ (∃ a : F, p = C a) ∨
    (∃ a ∈ S, ∃ b ∈ S, p = a + b) ∨ (∃ a ∈ S, ∃ b ∈ S, p = a * b)

theorem cutOp_mono {S T : Set A} (h : S ⊆ T) {p : A} (hp : CutOp S p) :
    CutOp T p := by
  rcases hp with hx | hc | ⟨a, ha, b, hb, he⟩ | ⟨a, ha, b, hb, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨a, h ha, b, h hb, he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, h ha, b, h hb, he⟩))

def CutPool (s : ℕ) (S : Set A) : Prop :=
  ∃ l : ℕ → A, (∀ k, CutOp (CutSeen l k) (l k)) ∧ S ⊆ CutSeen l s

theorem cutPool_mono {s t : ℕ} {S T : Set A} (h : CutPool s S) (hst : s ≤ t)
    (hTS : T ⊆ S) : CutPool t T := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, hl, ?_⟩
  intro q hq
  obtain ⟨i, hi, he⟩ := hs (hTS hq)
  exact ⟨i, hi.trans_le hst, he⟩

theorem cutPool_push {s : ℕ} {S : Set A} (h : CutPool s S) {p : A}
    (hp : CutOp S p) : CutPool (s+1) (insert p S) := by
  obtain ⟨l, hl, hs⟩ := h
  let L (k : ℕ) := if k < s then l k else if k = s then p else C (0 : F)
  have prev {t : ℕ} (ht : t ≤ s) : CutSeen l t ⊆ CutSeen L t := by
    rintro q ⟨i, hi, he⟩
    exact ⟨i, hi, by simpa [L, hi.trans_le ht] using he⟩
  refine ⟨L, ?_, ?_⟩
  · intro k
    by_cases hk : k < s
    · rw [show L k = l k by simp [L, hk]]
      exact cutOp_mono (prev hk.le) (hl k)
    · by_cases he : k = s
      · subst k
        rw [show L s = p by simp [L]]
        exact cutOp_mono (hs.trans (prev le_rfl)) hp
      · exact Or.inr (Or.inl ⟨0, by simp [L, hk, he]⟩)
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact ⟨s, Nat.lt_succ_self _, by simp [L]⟩
    · obtain ⟨i, hi, ei⟩ := prev le_rfl (hs hq)
      exact ⟨i, by omega, ei⟩

theorem cutPool_output {s : ℕ} {S : Set A} (h : CutPool s S) {p : A}
    (hp : p ∈ S) : Computes p s := by
  obtain ⟨l, hl, hs⟩ := h
  refine ⟨l, ?_, hs hp⟩
  intro k _
  rcases hl k with hx | hc |
    ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩ | ⟨a, ⟨i, hi, ei⟩, b, ⟨j, hj, ej⟩, he⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa [ei, ej] using he⟩))

def CutPay (S : Set A) (d : ℕ) (p : A) : Prop :=
  ∀ {T : Set A} {n : ℕ}, S ⊆ T → CutPool n T → CutPool (n+d) (insert p T)

def CutAtom (S : Set A) (p : A) : Prop :=
  p ∈ S ∨ (∃ v : V, p = X v) ∨ ∃ c : F, p = C c

theorem cutPay_atom {S : Set A} {p : A} (ha : CutAtom S p) : CutPay S 1 p := by
  intro T n hST hn
  rcases ha with hp | hv | hc
  · refine cutPool_mono hn (by omega) ?_
    intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact hST hp
    · exact hq
  · exact cutPool_push hn (Or.inl hv)
  · exact cutPool_push hn (Or.inr (Or.inl hc))

theorem cutPay_both {S : Set A} {d e : ℕ} {p q z : A}
    (hp : CutPay S d p) (hq : CutPay S e q)
    (op : ∀ T : Set A, p ∈ T → q ∈ T → CutOp T z) : CutPay S (d+e+1) z := by
  intro T n hST hn
  have h₁ := hp hST hn
  have h₂ := hq (hST.trans (Set.subset_insert _ _)) h₁
  have h₃ := cutPool_push h₂ (op _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert _ _))
  refine cutPool_mono h₃ (by omega) ?_
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl | ha
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ha))

theorem cutPay_add {S : Set A} {d e : ℕ} {p q : A} (hp : CutPay S d p)
    (hq : CutPay S e q) : CutPay S (d+e+1) (p+q) :=
  cutPay_both hp hq fun _ a b => Or.inr (Or.inr (Or.inl ⟨p, a, q, b, rfl⟩))

theorem cutPay_mul {S : Set A} {d e : ℕ} {p q : A} (hp : CutPay S d p)
    (hq : CutPay S e q) : CutPay S (d+e+1) (p*q) :=
  cutPay_both hp hq fun _ a b => Or.inr (Or.inr (Or.inr ⟨p, a, q, b, rfl⟩))

theorem cutPay_sum {I : Type} (t : Finset I) (f : I → A) {S : Set A} {B : ℕ}
    (h : ∀ i ∈ t, CutPay S B (f i)) : CutPay S (1+t.card*(B+1)) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have hzero : CutAtom S (0 : A) := Or.inr (Or.inr ⟨0, by simp⟩)
    simpa using cutPay_atom hzero
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self _ _)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have hc : 1 + (insert i t).card*(B+1) = B+(1+t.card*(B+1))+1 := by
      rw [show (insert i t).card = t.card+1 by simp [hi]]
      ring
    rw [Finset.sum_insert hi, hc]
    exact cutPay_add h₁ h₂

theorem cutPay_batch {I : Type} (t : Finset I) (x : I → A) {S : Set A} {B n : ℕ}
    (h : ∀ i ∈ t, CutPay S B (x i)) (hp : CutPool n S) :
    CutPool (n+t.card*B) ({p | ∃ i ∈ t, x i = p} ∪ S) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hp
  | @insert i t hi ih =>
    have h₀ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h₁ := (h i (Finset.mem_insert_self _ _))
      (show S ⊆ ({p | ∃ j ∈ t, x j = p} ∪ S) from fun _ hz => Or.inr hz) h₀
    refine cutPool_mono h₁ ?_ ?_
    · rw [show (insert i t).card = t.card+1 by simp [hi], Nat.add_mul, Nat.one_mul]
      omega
    · intro z hz
      rcases hz with ⟨j, hj, ej⟩ | hz
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Set.mem_insert_iff.mpr (Or.inl ej.symm)
        · exact Set.mem_insert_of_mem _ (Or.inl ⟨j, hj, ej⟩)
      · exact Set.mem_insert_of_mem _ (Or.inr hz)

def cutTensorPast {D : Type} (x : ℕ → D → A) (g : ℕ) : Set A :=
  {p | ∃ h < g, ∃ i, x h i = p}

theorem cut_tensor_simulation (s w : ℕ) (x : ℕ → Fin (w+1) → A)
    (step : ∀ g < s, ∀ k, ∃ a b : (Fin (w+1) × Fin (w+1)) → A,
      ∃ c : (Fin (w+1) × Fin (w+1)) → F,
        (∀ i, CutAtom (cutTensorPast x g) (a i) ∧ CutAtom (cutTensorPast x g) (b i)) ∧
        x g k = ∑ i, C (c i) * a i * b i)
    {g : ℕ} (hg : g < s) (k : Fin (w+1)) : Computes (x g k) (7*s*(w+1)^3) := by
  classical
  let B := 1 + ((w+1)*(w+1))*6
  have build : ∀ t ≤ s, CutPool (t*((w+1)*B)) (cutTensorPast x t) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨fun _ => C 0, fun _ => Or.inr (Or.inl ⟨0, rfl⟩), ?_⟩
      rintro p ⟨j, hj, _⟩
      omega
    | succ t ih =>
      have h := ih (by omega)
      have terms (j : Fin (w+1)) : CutPay (cutTensorPast x t) B (x t j) := by
        obtain ⟨a, b, c, hat, hx⟩ := step t (by omega) j
        have hterm (i : Fin (w+1) × Fin (w+1)) :
            CutPay (cutTensorPast x t) 5 (C (c i) * a i * b i) := by
          have hc : CutAtom (cutTensorPast x t) (C (c i)) := Or.inr (Or.inr ⟨_, rfl⟩)
          exact cutPay_mul (cutPay_mul (cutPay_atom hc) (cutPay_atom (hat i).1))
            (cutPay_atom (hat i).2)
        rw [hx]
        simpa [B, Fintype.card_prod] using
          cutPay_sum Finset.univ (fun i => C (c i) * a i * b i) (fun i _ => hterm i)
      have hu := cutPay_batch Finset.univ (x t) (fun i _ => terms i) h
      refine cutPool_mono hu (by simp [Nat.succ_mul]) ?_
      rintro q ⟨j, hj, i, rfl⟩
      by_cases he : j = t
      · subst j
        exact Or.inl ⟨i, Finset.mem_univ _, rfl⟩
      · exact Or.inr ⟨j, by omega, i, rfl⟩
  have hc : s*((w+1)*B) ≤ 7*s*(w+1)^3 := by
    dsimp [B]
    ring_nf <;> omega
  have hout := cutPool_mono (build s le_rfl) hc
    (show cutTensorPast x s ⊆ cutTensorPast x s from fun _ h => h)
  exact cutPool_output hout ⟨g, hg, k, rfl⟩

end TensorLayout

theorem cut_one_bit_factor {F I : Type} [Field F] [Fintype I] (u : Bool → F)
    (c : Bool × I → F) :
    (∑ e : Bool × I, u e.1 * c e) = ∑ b : Bool, u b * ∑ i, c (b,i) := by
  rw [Fintype.sum_prod_type (fun e : Bool × I => u e.1 * c e)]
  simp only [Finset.mul_sum]

theorem cut_disjoint_factor {F I J : Type} [Field F] [Fintype I] [Fintype J]
    (u : I → F) (c : J → F) :
    (∑ e : I × J, u e.1 * c e.2) = (∑ i, u i) * ∑ j, c j := by
  rw [Fintype.sum_prod_type (fun e : I × J => u e.1 * c e.2), Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem cut_basis_entry {F M N Z ι κ : Type} [Field F]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    [AddCommGroup Z] [Module F Z] [Fintype ι] [Fintype κ]
    (D : Module.Basis ι F M) (E : Module.Basis κ F N)
    (B : M →ₗ[F] N →ₗ[F] Z) (t : Z →ₗ[F] F) (x : M) (y : N) :
    t (B x y) =
      ∑ i, ∑ j, (D.repr x i) * ((E.repr y j) * t (B (D i) (E j))) := by
  classical
  calc
    _ = t (B (∑ i, D.repr x i • D i) (∑ j, E.repr y j • E j)) := by
      rw [D.sum_repr, E.sum_repr]
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        Finset.smul_sum, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
```
