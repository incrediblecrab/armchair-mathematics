import Mathlib

open MvPolynomial

namespace Problem

def Computes {R : Type} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f

structure Family (F : Type) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F

attribute [instance] Family.fin

def VP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}

def VNP (F : Type) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}

def P : Prop := ∀ (F : Type) [Field F], VP F ⊂ VNP F


open scoped BigOperators

namespace HPWitness
noncomputable section

variable {I A : Type*}

def bit [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

def HotAt (b : I → Bool) (j : I) : Prop :=
  b j = true ∧ ∀ k, k ≠ j → b k = false

theorem unique_iff_hot (b : I → Bool) :
    (∃! j, b j = true) ↔ ∃ j, HotAt b j := by
  constructor
  · rintro ⟨j, hj, hu⟩
    refine ⟨j, hj, fun k hkj => ?_⟩
    cases hk : b k with
    | false => rfl
    | true => exact (hkj (hu k hk)).elim
  · rintro ⟨j, hj, ho⟩
    refine ⟨j, hj, ?_⟩
    intro k hk
    by_contra hkj
    simpa [hk] using ho k hkj

section
variable [Fintype I] [DecidableEq I] [CommRing A]

def term (z : I → A) (j : I) : A :=
  z j * ∏ k ∈ Finset.univ.erase j, (1 - z k)

def hot (z : I → A) : A := ∑ j, term z j

theorem term_on {b : I → Bool} {j : I} (h : HotAt b j) :
    term (fun k => bit (A := A) (b k)) j = 1 := by
  have hp : (∏ k ∈ Finset.univ.erase j, (1 - bit (A := A) (b k))) = 1 := by
    apply Finset.prod_eq_one
    intro k hk
    simp [bit, h.2 k (Finset.mem_erase.mp hk).1]
  unfold term
  rw [hp]
  simp [bit, h.1]

theorem term_off {b : I → Bool} {j : I} (h : ¬ HotAt b j) :
    term (fun k => bit (A := A) (b k)) j = 0 := by
  classical
  by_cases hj : b j = true
  · by_cases hs : ∀ k, k ≠ j → b k = false
    · exact (h ⟨hj, hs⟩).elim
    push Not at hs
    obtain ⟨k, hkj, hk⟩ := hs
    have hkt : b k = true := by cases hb : b k <;> simp_all
    have hp : (∏ t ∈ Finset.univ.erase j, (1 - bit (A := A) (b t))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
        (by simp [bit, hkt])
    unfold term
    rw [hp, mul_zero]
  · simp [term, bit, hj]

theorem hot_on (b : I → Bool) (hu : ∃! j, b j = true) :
    hot (fun k => bit (A := A) (b k)) = 1 := by
  obtain ⟨j, h⟩ := (unique_iff_hot b).mp hu
  unfold hot
  rw [Finset.sum_eq_single j]
  · exact term_on h
  · intro k _ hkj
    apply term_off
    intro hk
    simpa [hk.1] using h.2 k hkj
  · simp

theorem hot_off (b : I → Bool) (hu : ¬ ∃! j, b j = true) :
    hot (fun k => bit (A := A) (b k)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  exact term_off (fun h => hu ((unique_iff_hot b).mpr ⟨j, h⟩))

end

def Good (b : I × I → Bool) : Prop :=
  (∀ i, ∃! v, b (i, v) = true) ∧ (∀ v, ∃! i, b (i, v) = true)

section
variable [DecidableEq I]

def mat (σ : Equiv.Perm I) (p : I × I) : Bool := decide (σ p.1 = p.2)

theorem mat_injective : Function.Injective (mat (I := I)) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hi : mat σ (i, σ i) = true := by simp [mat]
  rw [h] at hi
  exact (of_decide_eq_true hi : τ i = σ i).symm

theorem good_mat (σ : Equiv.Perm I) : Good (mat σ) := by
  constructor
  · intro i
    refine ⟨σ i, by simp [mat], ?_⟩
    intro v hv
    exact (of_decide_eq_true hv : σ i = v).symm
  · intro v
    refine ⟨σ.symm v, by simp [mat], ?_⟩
    intro i hi
    apply σ.injective
    simpa using (of_decide_eq_true hi : σ i = v)

theorem good_iff (b : I × I → Bool) : Good b ↔ ∃ σ, b = mat σ := by
  classical
  constructor
  · rintro ⟨hr, hc⟩
    let f (i : I) : I := (hr i).exists.choose
    have hf (i : I) : b (i, f i) = true := (hr i).exists.choose_spec
    have hu {i v : I} (h : b (i, v) = true) : v = f i := (hr i).unique h (hf i)
    have bij : Function.Bijective f := by
      constructor
      · intro i j hij
        exact (hc (f j)).unique (hij ▸ hf i) (hf j)
      · intro v
        obtain ⟨i, hi⟩ := (hc v).exists
        exact ⟨i, (hu hi).symm⟩
    refine ⟨Equiv.ofBijective f bij, ?_⟩
    funext p
    obtain ⟨i, v⟩ := p
    change b (i, v) = decide (f i = v)
    by_cases hv : f i = v
    · subst v
      simpa using hf i
    · have hb : b (i, v) = false := by
        cases h : b (i, v) with
        | false => rfl
        | true => exact (hv (hu h).symm).elim
      simp [hv, hb]
  · rintro ⟨σ, rfl⟩
    exact good_mat σ

variable [Fintype I]

def edge [CommSemiring A] (y x : I × I → A) (i j : I) : A :=
  ∑ u, ∑ v, y (i, u) * x (u, v) * y (j, v)

theorem edge_mat [CommSemiring A] (σ : Equiv.Perm I) (x : I × I → A) (i j : I) :
    edge (fun p => bit (mat σ p)) x i j = x (σ i, σ j) := by
  unfold edge
  rw [Finset.sum_eq_single (σ i)]
  · rw [Finset.sum_eq_single (σ j)]
    · simp [mat, bit]
    · intro v _ hv
      simp [mat, bit, Ne.symm hv]
    · simp
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro v _
    simp [mat, bit, Ne.symm hu]
  · simp

theorem sum_supported [AddCommMonoid A]
    (G : (I × I → Bool) → A) (w : Equiv.Perm I → A)
    (hon : ∀ σ, G (mat σ) = w σ) (hoff : ∀ b, ¬ Good b → G b = 0) :
    (∑ b, G b) = ∑ σ, w σ := by
  classical
  calc
    (∑ b, G b) = ∑ b, ∑ σ : Equiv.Perm I, if b = mat σ then w σ else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hg : Good b
      · obtain ⟨σ, rfl⟩ := (good_iff b).mp hg
        simpa [(mat_injective (I := I)).eq_iff] using hon σ
      · have hb : ∀ σ : Equiv.Perm I, b ≠ mat σ := by
          rintro σ rfl
          exact hg (good_mat σ)
        simp [hoff b hg, hb]
    _ = ∑ σ, w σ := by
      rw [Finset.sum_comm]
      simp

end

abbrev Vertex (n : ℕ) := Fin (n + 1)
abbrev Cell (n : ℕ) := Vertex n × Vertex n
abbrev slots (n : ℕ) := (n + 1) * (n + 1)

def verify [CommRing A] {n : ℕ} (x y : Cell n → A) : A :=
  ((∏ i : Vertex n, hot (fun v => y (i, v))) *
   (∏ v : Vertex n, hot (fun i => y (i, v)))) *
   ∏ i : Fin n, edge y x i.castSucc i.succ

theorem verify_perm [CommRing A] {n : ℕ} (σ : Equiv.Perm (Vertex n)) (x : Cell n → A) :
    verify x (fun p => bit (mat σ p)) = ∏ i : Fin n, x (σ i.castSucc, σ i.succ) := by
  have hr (i : Vertex n) : hot (fun v => bit (A := A) (mat σ (i, v))) = 1 :=
    hot_on _ ((good_mat σ).1 i)
  have hc (v : Vertex n) : hot (fun i => bit (A := A) (mat σ (i, v))) = 1 :=
    hot_on _ ((good_mat σ).2 v)
  simp [verify, hr, hc, edge_mat]

theorem verify_off [CommRing A] {n : ℕ} (x : Cell n → A) (b : Cell n → Bool)
    (hb : ¬ Good b) : verify x (fun p => bit (b p)) = 0 := by
  by_cases hr : ∀ i, ∃! v, b (i, v) = true
  · have hc : ¬ ∀ v, ∃! i, b (i, v) = true := fun hc => hb ⟨hr, hc⟩
    obtain ⟨v, hv⟩ := not_forall.mp hc
    have hz : (∏ w : Vertex n, hot (fun i => bit (A := A) (b (i, w)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ v) (hot_off _ hv)
    simp [verify, hz]
  · obtain ⟨i, hi⟩ := not_forall.mp hr
    have hz : (∏ j : Vertex n, hot (fun v => bit (A := A) (b (j, v)))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hot_off _ hi)
    simp [verify, hz]

def assignments (n : ℕ) : (Fin (slots n) → Bool) ≃ (Cell n → Bool) where
  toFun e p := e (finProdFinEquiv p)
  invFun b k := b (finProdFinEquiv.symm k)
  left_inv e := by
    funext k
    exact congrArg e (finProdFinEquiv.apply_symm_apply k)
  right_inv b := by
    funext p
    exact congrArg b (finProdFinEquiv.symm_apply_apply p)

def verifier (F : Type) [Field F] (n : ℕ) : MvPolynomial (Cell n ⊕ Fin (slots n)) F :=
  verify (n := n) (fun p => X (Sum.inl p)) (fun p => X (Sum.inr (finProdFinEquiv p)))

def path (F : Type) [Field F] (n : ℕ) : MvPolynomial (Cell n) F :=
  ∑ σ : Equiv.Perm (Vertex n), ∏ i : Fin n, X (σ i.castSucc, σ i.succ)

theorem eval_verifier (F : Type) [Field F] (n : ℕ) (e : Fin (slots n) → Bool) :
    aeval (Sum.elim (X : Cell n → MvPolynomial (Cell n) F)
      (fun i => if e i then 1 else 0)) (verifier F n) =
    verify (X : Cell n → MvPolynomial (Cell n) F) (fun p => bit (assignments n e p)) := by
  simp [verifier, verify, hot, term, edge, assignments, bit, map_sum, map_prod]

theorem path_witness (F : Type) [Field F] (n : ℕ) :
    path F n = ∑ e : Fin (slots n) → Bool,
      aeval (Sum.elim X (fun i => if e i then 1 else 0)) (verifier F n) := by
  classical
  let G (b : Cell n → Bool) :=
    verify (X : Cell n → MvPolynomial (Cell n) F) (fun p => bit (b p))
  unfold path
  symm
  calc
    _ = ∑ e : Fin (slots n) → Bool, G (assignments n e) :=
      Finset.sum_congr rfl (fun e _ => eval_verifier F n e)
    _ = ∑ b : Cell n → Bool, G b := (assignments n).sum_comp G
    _ = _ := sum_supported G _ (fun σ => verify_perm σ _) (fun b hb => verify_off _ b hb)

section Size
variable {V F : Type} [Field F]

private def Gate (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem shiftGate {l L : ℕ → MvPolynomial V F} {k : ℕ} (d : ℕ)
    (hg : Gate l k) (he : ∀ u ≤ k, L (d + u) = l u) : Gate L (d + k) := by
  unfold Gate at hg ⊢
  rw [he k le_rfl]
  rcases hg with hv | hc | ⟨i, hi, j, hj, h⟩ | ⟨i, hi, j, hj, h⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨d+i, by omega, d+j, by omega, by
      rw [he i hi.le, he j hj.le]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d+i, by omega, d+j, by omega, by
      rw [he i hi.le, he j hj.le]; exact h⟩))

private theorem pad {p : MvPolynomial V F} {s t : ℕ} (hp : Computes p s)
    (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  let L (k : ℕ) := if k < s then l k else C (0 : F)
  refine ⟨L, ?_, i, by omega, by simpa [L, hi] using hout⟩
  intro k _
  change Gate L k
  by_cases hk : k < s
  · have he (u : ℕ) (hu : u ≤ k) : L (0 + u) = l u := by
      have hus : u < s := by omega
      simp [L, hus]
    simpa only [Nat.zero_add] using shiftGate 0 (show Gate l k from hl k hk) he
  · exact Or.inr (Or.inl ⟨0, by simp [L, hk]⟩)

private theorem combine {p q r : MvPolynomial V F} {s t : ℕ}
    (hp : Computes p s) (hq : Computes q t) (h : r = p+q ∨ r = p*q) :
    Computes r (s+t+1) := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  obtain ⟨m, hm, j, hj, mout⟩ := hq
  let L (k : ℕ) := if k < s then l k else if k < s+t then m (k-s) else r
  have left (u : ℕ) (hu : u < s) : L u = l u := by simp [L, hu]
  have right (u : ℕ) (hu : u < t) : L (s+u) = m u := by
    have ha : ¬ s+u < s := by omega
    have hb : s+u < s+t := by omega
    simp [L, ha, hb]
  have last : L (s+t) = r := by
    have ha : ¬ s+t < s := by omega
    simp [L, ha]
  refine ⟨L, ?_, s+t, by omega, last⟩
  intro k hk
  change Gate L k
  by_cases hk₁ : k < s
  · have he (u : ℕ) (hu : u ≤ k) : L (0+u) = l u := by
      simpa only [Nat.zero_add] using left u (by omega)
    simpa only [Nat.zero_add] using shiftGate 0 (show Gate l k from hl k hk₁) he
  by_cases hk₂ : k < s+t
  · have hd : k-s < t := by omega
    have hb : s+(k-s) = k := by omega
    rw [← hb]
    exact shiftGate s (show Gate m (k-s) from hm _ hd) (fun u hu => right u (by omega))
  · have he : k = s+t := by omega
    subst k
    have hv : L i = p := (left i hi).trans hout
    have hw : L (s+j) = q := (right j hj).trans mout
    rcases h with ha | hm'
    · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, s+j, by omega, by rw [last, hv, hw, ha]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, s+j, by omega, by rw [last, hv, hw, hm']⟩))

private def Fits (p : MvPolynomial V F) (s : ℕ) : Prop :=
  Computes p s ∧ p.totalDegree ≤ s

private theorem fits_mono {p : MvPolynomial V F} {s t : ℕ} (hp : Fits p s)
    (hst : s ≤ t) : Fits p t := ⟨pad hp.1 hst, hp.2.trans hst⟩

private theorem fits_X (v : V) : Fits (X v : MvPolynomial V F) 1 := by
  refine ⟨⟨fun _ => X v, fun _ _ => Or.inl ⟨v, rfl⟩, 0, by decide, rfl⟩, ?_⟩
  simp

private theorem fits_C (a : F) : Fits (C a : MvPolynomial V F) 1 := by
  refine ⟨⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by decide, rfl⟩, ?_⟩
  simp

private theorem fits_zero : Fits (0 : MvPolynomial V F) 1 := by
  simpa using fits_C (V := V) (0 : F)

private theorem fits_one : Fits (1 : MvPolynomial V F) 1 := by
  simpa using fits_C (V := V) (1 : F)

private theorem fits_add {p q : MvPolynomial V F} {s t : ℕ} (hp : Fits p s) (hq : Fits q t) :
    Fits (p+q) (s+t+1) := by
  refine ⟨combine hp.1 hq.1 (Or.inl rfl), ?_⟩
  have hd := MvPolynomial.totalDegree_add p q
  have ha := hp.2
  have hb := hq.2
  omega

private theorem fits_mul {p q : MvPolynomial V F} {s t : ℕ} (hp : Fits p s) (hq : Fits q t) :
    Fits (p*q) (s+t+1) := by
  refine ⟨combine hp.1 hq.1 (Or.inr rfl), ?_⟩
  have hd := MvPolynomial.totalDegree_mul p q
  have ha := hp.2
  have hb := hq.2
  omega

private def fc (m b : ℕ) := 1 + m*(b+1)

private theorem fits_fold {J : Type*} (S : Finset J) (z : J → MvPolynomial V F) (b : ℕ) :
    (∀ i ∈ S, Fits (z i) b) →
      Fits (∑ i ∈ S, z i) (fc S.card b) ∧ Fits (∏ i ∈ S, z i) (fc S.card b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simpa [fc] using And.intro (fits_zero (V := V) (F := F)) (fits_one (V := V) (F := F))
  | @insert i S hi ih =>
    intro h
    have h₁ := h i (by simp)
    obtain ⟨hs, hp⟩ := ih (fun j hj => h j (by simp [hj]))
    have he : fc (insert i S).card b = b + fc S.card b + 1 := by
      simp [fc, hi]
      ring
    rw [Finset.sum_insert hi, Finset.prod_insert hi, he]
    exact ⟨fits_add h₁ hs, fits_mul h₁ hp⟩

private theorem fits_sum {J : Type*} [Fintype J] (z : J → MvPolynomial V F) {b : ℕ}
    (h : ∀ i, Fits (z i) b) : Fits (∑ i, z i) (fc (Fintype.card J) b) :=
  (fits_fold Finset.univ z b (fun i _ => h i)).1

private theorem fits_prod {J : Type*} [Fintype J] (z : J → MvPolynomial V F) {b : ℕ}
    (h : ∀ i, Fits (z i) b) : Fits (∏ i, z i) (fc (Fintype.card J) b) :=
  (fits_fold Finset.univ z b (fun i _ => h i)).2

private def hotCost (m : ℕ) := fc m (1 + fc m 5 + 1)
private def edgeCost (m : ℕ) := fc m (fc m 5)
def verifyCost (n : ℕ) :=
  (fc (n+1) (hotCost (n+1)) + fc (n+1) (hotCost (n+1)) + 1) + fc n (edgeCost (n+1)) + 1

theorem verifyCost_eq (n : ℕ) : verifyCost n = 18*n^3 + 58*n^2 + 66*n + 29 := by
  unfold verifyCost hotCost edgeCost fc
  ring

private theorem fits_hot {J : Type} [Fintype J] [DecidableEq J] (z : J → MvPolynomial V F)
    (hz : ∀ i, Fits (z i) 1) : Fits (hot z) (hotCost (Fintype.card J)) := by
  apply fits_sum
  intro j
  apply fits_mul (hz j)
  let S := (Finset.univ : Finset J).erase j
  have hs (i : J) : Fits (1-z i) 5 := by
    simpa [sub_eq_add_neg] using
      fits_add (fits_one (V := V) (F := F)) (fits_mul (fits_C (-1 : F)) (hz i))
  have hc : S.card ≤ Fintype.card J := Finset.card_le_card (Finset.subset_univ S)
  apply fits_mono (fits_fold S (fun i => 1-z i) 5 (fun i _ => hs i)).2
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) 1

private theorem fits_edge {J : Type} [Fintype J] (x y : J × J → MvPolynomial V F)
    (hx : ∀ p, Fits (x p) 1) (hy : ∀ p, Fits (y p) 1) (i j : J) :
    Fits (edge y x i j) (edgeCost (Fintype.card J)) := by
  apply fits_sum
  intro u
  apply fits_sum
  intro v
  exact fits_mul (fits_mul (hy _) (hx _)) (hy _)

private theorem fits_verify {n : ℕ} (x y : Cell n → MvPolynomial V F)
    (hx : ∀ p, Fits (x p) 1) (hy : ∀ p, Fits (y p) 1) :
    Fits (verify x y) (verifyCost n) := by
  have hr := fits_prod _ (fun i : Vertex n =>
    fits_hot (fun v => y (i,v)) (fun v => hy (i,v)))
  have hc := fits_prod _ (fun v : Vertex n =>
    fits_hot (fun i => y (i,v)) (fun i => hy (i,v)))
  have he := fits_prod _ (fun i : Fin n => fits_edge x y hx hy i.castSucc i.succ)
  simpa only [verify, verifyCost, Vertex, Fintype.card_fin] using fits_mul (fits_mul hr hc) he

theorem verifier_bound (F : Type) [Field F] (n : ℕ) :
    Computes (verifier F n) (verifyCost n) ∧ (verifier F n).totalDegree ≤ verifyCost n :=
  fits_verify _ _ (fun _ => fits_X _) (fun _ => fits_X _)

private theorem budgets : ∀ n : ℕ,
    2 * ((n+1)*(n+1)) ≤ n^200+200 ∧ verifyCost n ≤ n^200+200
  | 0 => by norm_num [verifyCost_eq]
  | 1 => by norm_num [verifyCost_eq]
  | k+2 => by
    have hpow : (k+2)^10 ≤ (k+2)^200 := Nat.pow_le_pow_right (by omega) (by decide)
    have hb : (k+2)^10 ≤ (k+2)^200+200 := by omega
    constructor
    · refine le_trans ?_ hb
      ring_nf <;> omega
    · rw [verifyCost_eq]
      refine le_trans ?_ hb
      ring_nf <;> omega

end Size

def pathFamily (F : Type) [Field F] : Family F := { vars := Cell, poly := path F }

theorem path_mem_VNP (F : Type) [Field F] : pathFamily F ∈ VNP F := by
  refine ⟨slots, verifier F, ?_, path_witness F⟩
  refine ⟨200, ?_⟩
  intro n
  obtain ⟨hc, hs⟩ := budgets n
  obtain ⟨hg, hd⟩ := verifier_bound F n
  refine ⟨?_, hd.trans hs, pad hg hs⟩
  change Fintype.card (Cell n ⊕ Fin (slots n)) ≤ n^200+200
  simpa [Cell, Vertex, slots, two_mul] using hc

end
end HPWitness



end Problem
