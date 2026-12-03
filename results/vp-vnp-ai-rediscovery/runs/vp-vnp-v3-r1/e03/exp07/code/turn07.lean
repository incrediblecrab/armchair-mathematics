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


-- from e01/library/l00
theorem computes_rename {R V W : Type} [CommSemiring R] (h : V → W)
    {p : MvPolynomial V R} {s : ℕ} (hp : Computes p s) : Computes (rename h p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => rename h (l i), ?_, k, hk, congrArg (rename h) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · exact Or.inl ⟨h v, by simp [hv]⟩
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

-- from e01/library/l01
theorem eval_rename_inl_zero {R V : Type} [CommSemiring R]
    (p : MvPolynomial V R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0))
      (rename (Sum.inl : V → V ⊕ Fin 0) p) = p := by
  induction p using MvPolynomial.induction_on <;> simp_all

-- from e01/library/l02
theorem eval_zero_as_rename {R V : Type} [CommSemiring R]
    (q : MvPolynomial (V ⊕ Fin 0) R) (e : Fin 0 → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V R) (fun i => if e i then 1 else 0)) q =
      rename (Sum.elim id Fin.elim0 : V ⊕ Fin 0 → V) q := by
  induction q using MvPolynomial.induction_on <;> simp_all
  case mul_X p v ih =>
    cases v with
    | inl j => rfl
    | inr i => exact Fin.elim0 i

-- from e01/library/l03
theorem vp_iff_zero_witness {F : Type} [CommSemiring F] (f : Family F) :
    f ∈ VP F ↔ ∃ g : ∀ n, MvPolynomial (f.vars n ⊕ Fin 0) F,
      ({ vars := fun n => f.vars n ⊕ Fin 0, poly := g } : Family F) ∈ VP F ∧
        ∀ n, f.poly n = ∑ e : Fin 0 → Bool,
          aeval (Sum.elim X fun i => if e i then 1 else 0) (g n) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun n => rename (Sum.inl : f.vars n → f.vars n ⊕ Fin 0) (f.poly n), ?_, ?_⟩
    · refine ⟨a, fun n => ?_⟩
      obtain ⟨hv, hd, hs⟩ := ha n
      refine ⟨?_, ?_, computes_rename _ hs⟩
      · simpa using hv
      · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd
    · intro n
      simp only [eval_rename_inl_zero, Fintype.sum_unique]
  · rintro ⟨g, ⟨a, ha⟩, he⟩
    refine ⟨a, fun n => ?_⟩
    obtain ⟨hv, hd, hs⟩ := ha n
    have hn := he n
    simp only [eval_zero_as_rename, Fintype.sum_unique] at hn
    rw [hn]
    refine ⟨?_, ?_, computes_rename _ hs⟩
    · simpa using hv
    · exact le_trans (MvPolynomial.totalDegree_rename_le _ _) hd

-- from e01/library/l04
theorem vp_subset_vnp (F : Type) [CommSemiring F] : VP F ⊆ VNP F := by
  intro f hf
  obtain ⟨g, hg, he⟩ := (vp_iff_zero_witness f).mp hf
  exact ⟨fun _ => 0, g, hg, he⟩

-- from e01/library/l05
theorem notP_iff_field_eq : ¬ P ↔ ∃ (F : Type) (_ : Field F), VP F = VNP F := by
  classical
  simp only [P, Classical.not_forall]
  constructor
  · rintro ⟨F, inst, hn⟩
    let : Field F := inst
    refine ⟨F, inst, Set.Subset.antisymm (vp_subset_vnp F) ?_⟩
    by_contra h
    exact hn ⟨vp_subset_vnp F, h⟩
  · rintro ⟨F, inst, he⟩
    let : Field F := inst
    refine ⟨F, inst, ?_⟩
    rw [he]
    exact fun h => h.2 (fun _ hx => hx)

-- from e01/library/l06
noncomputable def plugBits {V : Type} {r : ℕ} (e : Fin r → Bool) :
    MvPolynomial (V ⊕ Fin r) (ZMod 2) →ₐ[ZMod 2] MvPolynomial V (ZMod 2) :=
  aeval (Sum.elim X fun i => if e i then 1 else 0)

-- from e01/library/l07
theorem plugBits_monomial_falseAt {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) (e : Fin r → Bool)
    (i : Fin r) (hi : d (.inr i) ≠ 0) (he : e i = false) :
    plugBits e (monomial d c) = 0 := by
  classical
  unfold plugBits
  rw [aeval_monomial]
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hi)
  simp [he, hi]

-- from e01/library/l08
theorem sum_plugBits_monomial {V : Type} {r : ℕ}
    (d : (V ⊕ Fin r) →₀ ℕ) (c : ZMod 2) :
    (∑ e : Fin r → Bool, plugBits e (monomial d c)) =
      if ∀ i, d (.inr i) ≠ 0 then plugBits (fun _ => true) (monomial d c) else 0 := by
  classical
  by_cases hd : ∀ i, d (.inr i) ≠ 0
  · rw [if_pos hd]
    apply Finset.sum_eq_single (fun _ => true)
    · intro e _ he
      by_cases h : ∀ i, e i = true
      · exact (he (funext h)).elim
      · push Not at h
        obtain ⟨i, hi⟩ := h
        exact plugBits_monomial_falseAt d c e i (hd i) (by cases h' : e i <;> simp_all)
    · simp
  · rw [if_neg hd]
    push Not at hd
    obtain ⟨i, hi⟩ := hd
    let flip (e : Fin r → Bool) := Function.update e i (!e i)
    apply Finset.sum_ninvolution flip
    · intro e
      have hsame : plugBits (flip e) (monomial d c) = plugBits e (monomial d c) := by
        unfold plugBits
        rw [aeval_monomial, aeval_monomial]
        congr 1
        apply Finset.prod_congr rfl
        rintro (v | j) hj
        · rfl
        · have hji : j ≠ i := by
            intro h
            subst j
            exact Finsupp.mem_support_iff.mp hj hi
          simp [flip, Function.update_of_ne hji]
      rw [hsame, CharTwo.add_self_eq_zero]
    · intro e _ h
      have hh := congrFun h i
      cases hb : e i <;> simp [flip, hb] at hh
    · simp
    · intro e
      funext j
      by_cases h : j = i
      · subst j
        simp [flip]
      · simp [flip, Function.update_of_ne h]

-- from e01/library/l09
theorem sum_plugBits_eq_support_sum {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) :
    (∑ e : Fin r → Bool, plugBits e p) =
      ∑ d ∈ p.support, if ∀ i, d (.inr i) ≠ 0 then
        plugBits (fun _ => true) (monomial d (coeff d p)) else 0 := by
  classical
  calc
    _ = ∑ e : Fin r → Bool, ∑ d ∈ p.support, plugBits e (monomial d (coeff d p)) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← map_sum]
      exact congrArg (plugBits e) p.as_sum
    _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, plugBits e (monomial d (coeff d p)) :=
      Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun d _ => sum_plugBits_monomial d (coeff d p)

-- from e01/library/l10
theorem arity_le_exponent_sum {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ)
    (hd : ∀ i, d (.inr i) ≠ 0) : r ≤ d.sum (fun _ n => n) := by
  classical
  let t := Finset.univ.image (Sum.inr : Fin r → V ⊕ Fin r)
  have hc : t.card = r := by
    simp [t, Finset.card_image_of_injective _ Sum.inr_injective]
  have hs : t ⊆ d.support := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (hd i)
  calc
    r = t.card := hc.symm
    _ ≤ d.support.card := Finset.card_le_card hs
    _ = ∑ _v ∈ d.support, 1 := by simp
    _ ≤ ∑ v ∈ d.support, d v := Finset.sum_le_sum fun v hv =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    _ = d.sum (fun _ n => n) := rfl

-- from e01/library/l11
theorem sum_plugBits_zero_of_degree_lt {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : p.totalDegree < r) :
    (∑ e : Fin r → Bool, plugBits e p) = 0 := by
  classical
  rw [sum_plugBits_eq_support_sum]
  apply Finset.sum_eq_zero
  intro d hd
  apply if_neg
  intro hall
  exact (Nat.not_le_of_lt hp) ((arity_le_exponent_sum d hall).trans (le_totalDegree hd))

namespace PackGates

def Gate {K W : Type} [Field K] (l : ℕ → MvPolynomial W K) (k : ℕ)
    (p : MvPolynomial W K) : Prop :=
  (∃ v : W, p = X v) ∨ (∃ a : K, p = C a) ∨
    (∃ i < k, ∃ j < k, p = l i + l j) ∨ (∃ i < k, ∃ j < k, p = l i * l j)

structure Stage (K W : Type) [Field K] (s : ℕ) where
  l : ℕ → MvPolynomial W K
  ok : ∀ k < s, Gate l k (l k)

def Stage.seen {K W : Type} [Field K] {s : ℕ} (B : Stage K W s) :
    Set (MvPolynomial W K) := {p | ∃ i < s, B.l i = p}

theorem gate_change {K W : Type} [Field K] {l g : ℕ → MvPolynomial W K}
    {k : ℕ} {p : MvPolynomial W K} (h : ∀ i < k, g i = l i)
    (hg : Gate l k p) : Gate g k p := by
  rcases hg with hv | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simpa only [h i hi, h j hj] using he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simpa only [h i hi, h j hj] using he⟩))

theorem push {K W : Type} [Field K] {s : ℕ} (B : Stage K W s)
    {p : MvPolynomial W K} (hp : Gate B.l s p) :
    ∃ E : Stage K W (s + 1), B.seen ⊆ E.seen ∧ p ∈ E.seen := by
  let g (i : ℕ) := if i < s then B.l i else p
  have old (i : ℕ) (hi : i < s) : g i = B.l i := if_pos hi
  have last : g s = p := if_neg (Nat.lt_irrefl s)
  have legal (i : ℕ) (hi : i < s + 1) : Gate g i (g i) := by
    by_cases h : i < s
    · rw [old i h]
      exact gate_change (fun j hj => old j (lt_trans hj h)) (B.ok i h)
    · have hh : i = s := by omega
      subst i
      rw [last]
      exact gate_change old hp
  let E : Stage K W (s + 1) := ⟨g, legal⟩
  refine ⟨E, ?_, s, Nat.lt_succ_self _, last⟩
  rintro q ⟨i, hi, he⟩
  exact ⟨i, by omega, (old i hi).trans he⟩

theorem mulGate {K W : Type} [Field K] {s : ℕ} (B : Stage K W s)
    {u v : MvPolynomial W K} (hu : u ∈ B.seen) (hv : v ∈ B.seen) :
    Gate B.l s (u * v) := by
  obtain ⟨i, hi, ei⟩ := hu
  obtain ⟨j, hj, ej⟩ := hv
  exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by rw [ei, ej]⟩))

theorem addGate {K W : Type} [Field K] {s : ℕ} (B : Stage K W s)
    {u v : MvPolynomial W K} (hu : u ∈ B.seen) (hv : v ∈ B.seen) :
    Gate B.l s (u + v) := by
  obtain ⟨i, hi, ei⟩ := hu
  obtain ⟨j, hj, ej⟩ := hv
  exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by rw [ei, ej]⟩))

theorem accum {K W : Type} [Field K] {s : ℕ} (B : Stage K W s)
    {u v : MvPolynomial W K} (hu : u ∈ B.seen) (hv : v ∈ B.seen) (a : K) :
    ∃ E : Stage K W (s + 3), B.seen ⊆ E.seen ∧ u + C a * v ∈ E.seen := by
  obtain ⟨B₁, m₁, hc⟩ := push B (p := C a) (Or.inr (Or.inl ⟨a, rfl⟩))
  obtain ⟨B₂, m₂, hm⟩ := push B₁ (mulGate B₁ hc (m₁ hv))
  obtain ⟨E, m₃, he⟩ := push B₂ (addGate B₂ (m₂ (m₁ hu)) hm)
  exact ⟨E, fun _ h => m₃ (m₂ (m₁ h)), he⟩

theorem powers {K W : Type} [Field K] (w : W) (r : ℕ) :
    ∃ B : Stage K W (2 + r), (0 : MvPolynomial W K) ∈ B.seen ∧
      ∀ j ≤ r, (X w : MvPolynomial W K) ^ (2 ^ j) ∈ B.seen := by
  induction r with
  | zero =>
    let g : ℕ → MvPolynomial W K := fun k => if k = 0 then C 0 else X w
    have hg : ∀ k < 2, Gate g k (g k) := by
      intro k _
      by_cases h : k = 0
      · exact Or.inr (Or.inl ⟨0, if_pos h⟩)
      · exact Or.inl ⟨w, if_neg h⟩
    let B : Stage K W 2 := ⟨g, hg⟩
    refine ⟨B, ⟨0, by decide, by simp [B, g]⟩, ?_⟩
    intro j hj
    have h : j = 0 := by omega
    subst j
    exact ⟨1, by decide, by simp [B, g]⟩
  | succ n ih =>
    obtain ⟨D, hz, h⟩ := ih
    obtain ⟨B, m, hx⟩ := push D (mulGate D (h n le_rfl) (h n le_rfl))
    refine ⟨B, m hz, ?_⟩
    intro j hj
    by_cases hle : j ≤ n
    · exact m (h j hle)
    · have he : j = n + 1 := by omega
      subst j
      simpa only [pow_succ (2 : ℕ) n, pow_mul, pow_two] using hx

theorem row {K W : Type} [Field K] {s : ℕ} (D : Stage K W s)
    (x : MvPolynomial W K) (a : ℕ → K) (hz : (0 : MvPolynomial W K) ∈ D.seen) (n : ℕ) :
    (∀ j < n, x ^ (2 ^ j) ∈ D.seen) →
      ∃ E : Stage K W (s + 3 * n), D.seen ⊆ E.seen ∧
        (∑ j ∈ Finset.range n, C (a j) * x ^ (2 ^ j)) ∈ E.seen := by
  induction n with
  | zero =>
    intro _
    exact ⟨D, fun _ h => h, by simpa using hz⟩
  | succ n ih =>
    intro hp
    obtain ⟨B, mb, hu⟩ := ih (fun j hj => hp j (by omega))
    obtain ⟨E, me, he⟩ := accum B hu (mb (hp n (Nat.lt_succ_self n))) (a n)
    rw [Nat.mul_succ, ← Nat.add_assoc, Finset.sum_range_succ]
    exact ⟨E, fun _ h => me (mb h), he⟩

theorem rows {K W : Type} [Field K] {s : ℕ} (D : Stage K W s)
    (x : MvPolynomial W K) (a : ℕ → ℕ → K) (r : ℕ) (hz : (0 : MvPolynomial W K) ∈ D.seen)
    (hp : ∀ j < r, x ^ (2 ^ j) ∈ D.seen) (n : ℕ) :
    ∃ E : Stage K W (s + (3 * r) * n), D.seen ⊆ E.seen ∧
      ∀ i < n, (∑ j ∈ Finset.range r, C (a i j) * x ^ (2 ^ j)) ∈ E.seen := by
  induction n with
  | zero =>
    refine ⟨D, fun _ h => h, ?_⟩
    intro i hi
    omega
  | succ n ih =>
    obtain ⟨B, mb, hprev⟩ := ih
    obtain ⟨E, me, he⟩ := row B x (a n) (mb hz) r (fun j hj => mb (hp j hj))
    rw [Nat.mul_succ, ← Nat.add_assoc]
    refine ⟨E, fun _ h => me (mb h), ?_⟩
    intro i hi
    by_cases h : i = n
    · subst i
      exact he
    · exact me (hprev i (by omega))

theorem splice {k K V W : Type} [Field k] [Field K] {s t : ℕ}
    (B : Stage K W t) (φ : MvPolynomial V k →+* MvPolynomial W K)
    (h0 : (0 : MvPolynomial W K) ∈ B.seen)
    (hC : ∀ c : k, ∃ d : K, φ (C c) = C d)
    (hX : ∀ v : V, (∃ w : W, φ (X v) = X w) ∨ φ (X v) ∈ B.seen)
    {p : MvPolynomial V k} (hp : Computes p s) : Computes (φ p) (t + s) := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let L (i : ℕ) := if i < t then B.l i else φ (l (i - t))
  have before (i : ℕ) (hi : i < t) : L i = B.l i := if_pos hi
  have after (j : ℕ) : L (t + j) = φ (l j) := by simp [L]
  refine ⟨L, ?_, t + o, by omega, (after o).trans (congrArg φ hout)⟩
  intro i hi
  change Gate L i (L i)
  by_cases h : i < t
  · rw [before i h]
    exact gate_change (fun j hj => before j (lt_trans hj h)) (B.ok i h)
  · let j := i - t
    have hj : j < s := by dsimp [j]; omega
    have he : i = t + j := by dsimp [j]; omega
    rw [he, after]
    rcases hl j hj with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨u, hu, v, hv, hadd⟩ | ⟨u, hu, v, hv, hmul⟩
    · rw [hv]
      rcases hX v with hv' | ⟨u, hu, eu⟩
      · exact Or.inl hv'
      · obtain ⟨z, hz, ez⟩ := h0
        exact Or.inr (Or.inr (Or.inl ⟨u, by omega, z, by omega, by
          rw [before u hu, before z hz, eu, ez, add_zero]⟩))
    · rw [hc]
      exact Or.inr (Or.inl (hC c))
    · exact Or.inr (Or.inr (Or.inl ⟨t + u, by omega, t + v, by omega, by
        simp only [after, hadd, map_add]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨t + u, by omega, t + v, by omega, by
        simp only [after, hmul, map_mul]⟩))

noncomputable def packedMV {k K V : Type} [Field k] [Field K] {r : ℕ}
    (ι : k →+* K) (a : ℕ → ℕ → K) :
    MvPolynomial (V ⊕ Fin r) k →+* MvPolynomial (Option V) K :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp ι)
    (Sum.elim (fun v => X (some v)) (fun i =>
      ∑ j ∈ Finset.range r, C (a i.val j) * X (none : Option V) ^ (2 ^ j)))

theorem packedMV_computes {k K V : Type} [Field k] [Field K] {r s : ℕ}
    (ι : k →+* K) (a : ℕ → ℕ → K) {p : MvPolynomial (V ⊕ Fin r) k}
    (hp : Computes p s) :
    Computes (packedMV ι a p) (2 + r + (3 * r) * r + s) := by
  obtain ⟨D, hz, hpow⟩ := powers (K := K) (none : Option V) r
  obtain ⟨B, mb, hb⟩ := rows D (X (none : Option V)) a r hz
    (fun j hj => hpow j (Nat.le_of_lt hj)) r
  refine splice B (packedMV ι a) (mb hz) ?_ ?_ hp
  · intro c
    exact ⟨ι c, by simp [packedMV]⟩
  · rintro (v | i)
    · exact Or.inl ⟨some v, by simp [packedMV]⟩
    · exact Or.inr (by simpa [packedMV] using hb i.val i.isLt)

noncomputable def binaryBasis (r : ℕ) (hr : r ≠ 0) :
    Module.Basis (Fin r) (ZMod 2) (GaloisField 2 r) := by
  letI : NeZero r := ⟨hr⟩
  exact Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 2 hr)

end PackGates



end Problem
