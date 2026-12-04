```lean
namespace CosetCensus

open _root_.Problem.Problem

variable {V I G : Type} [Fintype V] [Fintype I] [Group G] [Fintype G] [MulAction G V]

noncomputable def quotient (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (i j : I) : ℤ := by
  classical
  exact ∑ u, if lab u = j then signedNeighbor r (rep i) u else 0

theorem quotient_mul (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (x : I → ℤ) (i : I) :
    (∑ j, quotient r lab rep i j * x j) =
      ∑ u, signedNeighbor r (rep i) u * x (lab u) := by
  classical
  simp only [quotient, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by simp [ite_mul]

private theorem coeff_move {r : V → V → Prop} (e : V ≃ V)
    (he : ∀ a b, r (e a) (e b) ↔ r a b) (v w : V) :
    signedNeighbor r (e v) (e w) = signedNeighbor r v w := by
  classical
  have hp : (∃ u, r (e v) u ∧ r u (e w)) ↔ ∃ u, r v u ∧ r u w := by
    constructor
    · rintro ⟨b, hvb, hbw⟩
      obtain ⟨u, rfl⟩ := e.surjective b
      exact ⟨u, (he _ _).mp hvb, (he _ _).mp hbw⟩
    · rintro ⟨u, hvu, huw⟩
      exact ⟨e u, (he _ _).mpr hvu, (he _ _).mpr huw⟩
  have hn : (e w ≠ e v) ↔ w ≠ v :=
    ⟨fun h h' => h (congrArg e h'), fun h h' => h (e.injective h')⟩
  simp only [signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and, hn, he, hp]

private theorem sum_move {r : V → V → Prop} (e : V ≃ V)
    (he : ∀ a b, r (e a) (e b) ↔ r a b) (w : V → ℤ) (v : V) :
    (∑ u, signedNeighbor r v u * w (e u)) =
      ∑ u, signedNeighbor r (e v) u * w u := by
  calc
    _ = ∑ u, signedNeighbor r (e v) (e u) * w (e u) := by
      simp only [coeff_move e he]
    _ = _ := e.sum_comp (fun u => signedNeighbor r (e v) u * w u)

private def move (g : G) : V ≃ V :=
  ⟨fun v => g • v, fun v => g⁻¹ • v,
    fun v => by simp, fun v => by simp⟩

theorem strict_iff (r : V → V → Prop) (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v) :
    (∃ w : V → ℤ, (∀ v, 0 < w v) ∧
      ∀ v, 0 < ∑ u, signedNeighbor r v u * w u) ↔
    (∃ x : I → ℤ, (∀ i, 0 < x i) ∧
      ∀ i, 0 < ∑ j, quotient r lab rep i j * x j) := by
  classical
  constructor
  · rintro ⟨w, hw, hg⟩
    let A (v : V) := ∑ g : G, w (g • v)
    have pos (v : V) : 0 < A v :=
      Finset.sum_pos' (fun g _ => (hw (g • v)).le)
        ⟨1, Finset.mem_univ _, hw ((1 : G) • v)⟩
    have invariant (g : G) (v : V) : A (g • v) = A v := by
      let e : G ≃ G :=
        ⟨fun k => k*g, fun k => k*g⁻¹,
          fun k => by simp [mul_assoc], fun k => by simp [mul_assoc]⟩
      calc
        A (g • v) = ∑ k : G, w ((k*g) • v) := by simp only [A, smul_smul]
        _ = A v := e.sum_comp (fun k : G => w (k • v))
    have recover (u : V) : A (rep (lab u)) = A u := by
      obtain ⟨g, he⟩ := orbit u
      exact (invariant g _).symm.trans (congrArg A he)
    have gain (v : V) : 0 < ∑ u, signedNeighbor r v u * A u := by
      have one (g : G) : 0 < ∑ u, signedNeighbor r v u * w (g • u) := calc
        0 < ∑ u, signedNeighbor r (g • v) u * w u := hg _
        _ = _ := (sum_move (r := r) (move (V := V) g) (aut g) w v).symm
      simp only [A, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_pos' (fun g _ => (one g).le)
        ⟨1, Finset.mem_univ _, one 1⟩
    refine ⟨fun i => A (rep i), fun i => pos _, fun i => ?_⟩
    rw [quotient_mul]
    simpa only [recover] using gain (rep i)
  · rintro ⟨x, hx, hg⟩
    refine ⟨fun v => x (lab v), fun v => hx _, fun v => ?_⟩
    obtain ⟨g, hv⟩ := orbit v
    have h := hg (lab v)
    rw [quotient_mul] at h
    have e := sum_move (r := r) (move (V := V) g) (aut g)
      (fun u => x (lab u)) (rep (lab v))
    change (∑ u, signedNeighbor r (rep (lab v)) u * x (lab (g • u))) =
      ∑ u, signedNeighbor r (g • rep (lab v)) u * x (lab u) at e
    simp only [fixedLab, hv] at e
    exact lt_of_lt_of_eq h e

theorem weighted_row (r : V → V → Prop) (w : V → ℤ) (v : V) :
    (∑ u, signedNeighbor r v u * w u) =
      (firstNeighbors r v).sum w - (secondNeighbors r v).sum w := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun u => u ∈ s) = s := by
    ext u
    simp
  simp only [signedNeighbor, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ← Finset.sum_filter, hf]

theorem notP_of_quotient_gap [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (v u : V), r (g • v) (g • u) ↔ r v u)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (x : I → ℤ) (hx : ∀ i, 0 < x i)
    (hg : ∀ i, 0 < ∑ j, quotient r lab rep i j * x j) : ¬ P := by
  obtain ⟨w, hw, hg'⟩ :=
    (strict_iff r lab rep aut fixedLab orbit).mpr ⟨x, hx, hg⟩
  let z (u : V) := (w u).toNat
  have castZ (u : V) : (z u : ℤ) = w u := Int.toNat_of_nonneg (hw u).le
  apply notP_of_weighted_gap hr z
  · intro u
    have := castZ u
    have := hw u
    omega
  · intro i
    have gap := hg' i
    rw [weighted_row] at gap
    have h : (((secondNeighbors r i).sum z : ℕ) : ℤ) <
        (((firstNeighbors r i).sum z : ℕ) : ℤ) := by
      simpa only [Nat.cast_sum, castZ] using sub_pos.mp gap
    exact_mod_cast h

end CosetCensus
```
