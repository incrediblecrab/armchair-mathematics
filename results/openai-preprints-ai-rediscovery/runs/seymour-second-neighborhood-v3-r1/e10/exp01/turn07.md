```lean
namespace CosetDual

open _root_.Problem.Problem

attribute [local instance] Classical.propDecidable

noncomputable def transportCount (G : Type) [Group G] [Fintype G]
    {V : Type} [MulAction G V] (a b : V) : ℤ :=
  ∑ g : G, if g • a = b then 1 else 0

variable {V I G : Type} [Fintype V] [Fintype I] [Group G] [Fintype G] [MulAction G V]

private theorem count_nonneg (a b : V) : 0 ≤ transportCount G a b :=
  Finset.sum_nonneg fun g _ => by split <;> decide

private theorem count_diag (a : V) : 0 < transportCount G a a :=
  Finset.sum_pos' (fun g _ => by split <;> decide)
    ⟨1, Finset.mem_univ _, by simp⟩

private theorem count_move (g : G) (a b : V) :
    transportCount G (g • a) b = transportCount G a b := by
  let e : G ≃ G := ⟨fun k => k*g, fun k => k*g⁻¹,
    fun k => by simp [mul_assoc], fun k => by simp [mul_assoc]⟩
  calc
    _ = ∑ k : G, if (k*g) • a = b then (1 : ℤ) else 0 := by
      simp only [transportCount, smul_smul]
    _ = _ := e.sum_comp (fun k : G => if k • a = b then (1 : ℤ) else 0)

private theorem count_fiber (lab : V → I) (rep : I → V)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v) (a b : V) :
    transportCount G a b = if lab a = lab b then transportCount G b b else 0 := by
  by_cases h : lab a = lab b
  · rw [if_pos h]
    have eqRep (u : V) : transportCount G (rep (lab u)) b = transportCount G u b := by
      obtain ⟨g, hg⟩ := orbit u
      exact (count_move g _ b).symm.trans (congrArg (fun t => transportCount G t b) hg)
    exact (eqRep a).symm.trans ((congrArg (fun i => transportCount G (rep i) b) h).trans (eqRep b))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro g _
    exact if_neg (fun he => h ((fixedLab g a).symm.trans (congrArg lab he)))

private def move (g : G) : V ≃ V :=
  ⟨fun v => g • v, fun v => g⁻¹ • v, fun v => by simp, fun v => by simp⟩

theorem orbit_column (M : V → V → ℤ)
    (hM : ∀ (g : G) (a b : V), M (g • a) (g • b) = M a b)
    (lab : V → I) (rep : I → V)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v) (a b : V) :
    (∑ v, transportCount G a v * M v b) =
      (∑ v, if lab v = lab b then M a v else 0) * transportCount G b b := by
  have one (g : G) : M (g • a) b = ∑ v, M a v * (if g • v = b then 1 else 0) := by
    calc
      _ = ∑ v : V, if v = b then M (g • a) v else 0 := by simp
      _ = ∑ v : V, if g • v = b then M (g • a) (g • v) else 0 :=
        ((move (V := V) g).sum_comp (fun v => if v = b then M (g • a) v else 0)).symm
      _ = _ := by simp only [hM, mul_ite, mul_one, mul_zero]
  calc
    _ = ∑ g : G, M (g • a) b := by
      simp only [transportCount, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => by simp [ite_mul]
    _ = ∑ g : G, ∑ v, M a v * (if g • v = b then 1 else 0) :=
      Finset.sum_congr rfl fun g _ => one g
    _ = ∑ v, M a v * transportCount G v b := by
      rw [Finset.sum_comm]
      simp only [transportCount, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro v _
      rw [count_fiber lab rep fixedLab orbit v b]
      by_cases h : lab v = lab b <;> simp [h]

private theorem signed_move {r : V → V → Prop}
    (aut : ∀ (g : G) (a b : V), r (g • a) (g • b) ↔ r a b)
    (g : G) (a b : V) : signedNeighbor r (g • a) (g • b) = signedNeighbor r a b := by
  have path : (∃ t, r (g • a) t ∧ r t (g • b)) ↔ ∃ t, r a t ∧ r t b := by
    constructor
    · rintro ⟨t, hat, htb⟩
      obtain ⟨u, hu⟩ := (move (V := V) g).surjective t
      change g • u = t at hu
      subst t
      exact ⟨u, (aut g _ _).mp hat, (aut g _ _).mp htb⟩
    · rintro ⟨t, hat, htb⟩
      exact ⟨g • t, (aut g _ _).mpr hat, (aut g _ _).mpr htb⟩
  have ne : (g • b ≠ g • a) ↔ b ≠ a :=
    ⟨fun h e => h (congrArg (fun t => g • t) e),
      fun h e => h ((move (V := V) g).injective e)⟩
  simp only [signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
    Finset.mem_univ, true_and, ne, aut, path]

theorem good_blowups_of_upper_dual {W : Type} [Fintype W]
    (r : V → V → Prop) (hr : IsOriented r) (p : W → V) (hp : Function.Surjective p)
    (lab : V → I) (rep : I → V)
    (aut : ∀ (g : G) (a b : V), r (g • a) (g • b) ↔ r a b)
    (fixedLab : ∀ (g : G) (v : V), lab (g • v) = lab v)
    (orbit : ∀ v, ∃ g : G, g • rep (lab v) = v)
    (U : I → I → ℤ)
    (bound : ∀ i j, (∑ v, if lab v = j then signedNeighbor r (rep i) v else 0) ≤ U i j)
    (y : I → ℤ) (hy : ∀ i, 0 ≤ y i) (hpos : ∃ i, 0 < y i)
    (hd : ∀ j, (∑ i, y i * U i j) ≤ 0) :
    ∃ a : W, (firstNeighbors (fun u v => r (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => r (p u) (p v)) a).card := by
  let z (v : V) := ∑ i, y i * transportCount G (rep i) v
  apply good_of_blowup_dual hr hp z
  · exact fun v => Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (count_nonneg _ _)
  · obtain ⟨i, hi⟩ := hpos
    exact ⟨rep i, Finset.sum_pos' (fun k _ => mul_nonneg (hy k) (count_nonneg _ _))
      ⟨i, Finset.mem_univ _, mul_pos hi (count_diag _)⟩⟩
  · intro b
    have hc (i : I) := orbit_column (signedNeighbor r) (signed_move aut)
      lab rep fixedLab orbit (rep i) b
    calc
      _ = ∑ i, y i * ∑ v, transportCount G (rep i) v * signedNeighbor r v b := by
        simp only [z, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
      _ = (∑ i, y i * ∑ v, if lab v = lab b then signedNeighbor r (rep i) v else 0) *
          transportCount G b b := by
        simp_rw [hc]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm
      _ ≤ (∑ i, y i * U i (lab b)) * transportCount G b b :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i _) (hy i))
          (count_nonneg _ _)
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (hd _) (count_nonneg _ _)

end CosetDual
```
