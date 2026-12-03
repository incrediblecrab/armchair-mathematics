```lean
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
```
