import Mathlib

namespace Problem

noncomputable def averageDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)

def P : Prop :=
  ∀ r : ℕ, ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.CliqueFree r → 2 ≤ averageDegree G →
        c * (Fintype.card V : ℝ) * Real.log (averageDegree G) / averageDegree G ≤
          (G.indepNum : ℝ)


namespace Occupancy

theorem local_score {D Z K : ℝ} {m : ℕ}
    (hD : 1 ≤ D) (hZ : 1 ≤ Z) (hsize : Z ≤ (2 : ℝ) ^ m)
    (hmean : (m : ℝ) * Z ≤ 12 * K) :
    (1 + Z) * Real.log D ≤ 24 * (D + K) := by
  have hpD : 0 < D := by linarith
  have hpZ : 0 < Z := by linarith
  have hlZ : Real.log Z ≤ (m : ℝ) := calc
    _ ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hpZ hsize
    _ = (m : ℝ) * Real.log 2 := Real.log_pow _ _
    _ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
      (Nat.cast_nonneg _)
    _ = _ := mul_one _
  have ht := Real.log_le_sub_one_of_pos (div_pos hpD hpZ)
  rw [Real.log_div hpD.ne' hpZ.ne'] at ht
  have ha := mul_le_mul_of_nonneg_right ht hpZ.le
  simp only [sub_mul, div_mul_cancel₀ _ hpZ.ne', one_mul] at ha
  have hb := mul_le_mul_of_nonneg_right hlZ hpZ.le
  have hc := mul_le_mul_of_nonneg_right hZ (Real.log_nonneg hD)
  nlinarith only [ha, hb, hc, hmean, hpZ, hpD]

def Independent {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

noncomputable def choices {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    Finset (Finset V) := by
  classical
  exact S.powerset.filter (Independent G)

@[simp] theorem mem_choices {V : Type*} {G : SimpleGraph V} {s S : Finset V} :
    s ∈ choices G S ↔ s ⊆ S ∧ Independent G s := by
  classical
  simp [choices]

noncomputable def available {V : Type*} (G : SimpleGraph V) (N o : Finset V) :
    Finset V := by
  classical
  exact N.filter (fun x => ∀ y ∈ o, ¬ G.Adj x y)

@[simp] theorem mem_available {V : Type*} {G : SimpleGraph V} {N o : Finset V} {x : V} :
    x ∈ available G N o ↔ x ∈ N ∧ ∀ y ∈ o, ¬ G.Adj x y := by
  classical
  simp [available]

def fiber {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) : Finset (Finset V) :=
  (choices G Finset.univ).filter (fun t => t \ insert v N = o)

@[simp] theorem mem_fiber {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {N o t : Finset V} :
    t ∈ fiber G v N o ↔ Independent G t ∧ t \ insert v N = o := by
  simp [fiber]

theorem fiber_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (ho : Independent G o) (hsep : ∀ x ∈ o, x ≠ v ∧ x ∉ N) :
    fiber G v N o = insert (insert v o)
      ((choices G (available G N o)).image (fun j => j ∪ o)) := by
  classical
  have strip (t : Finset V) (he : t \ insert v N = o) (x : V) :
      x ∈ o ↔ x ∈ t ∧ x ≠ v ∧ x ∉ N := by
    rw [← he]
    simp [not_or]
  ext t
  rw [mem_fiber, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨ht, he⟩
    by_cases hv : v ∈ t
    · left
      ext x
      rw [Finset.mem_insert]
      have hn (hx : x ∈ t) (hxn : x ∈ N) := ht v hv x hx ((hN x).mp hxn)
      have hh := strip t he x
      by_cases h : x = v
      · subst x; tauto
      · tauto
    · right
      refine ⟨t ∩ N, mem_choices.mpr ⟨?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨hxt, hxn⟩ := Finset.mem_inter.mp hx
        exact mem_available.mpr ⟨hxn, fun y hy => ht x hxt y ((strip t he y).mp hy).1⟩
      · intro x hx y hy
        exact ht x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
      · ext x
        simp only [Finset.mem_union, Finset.mem_inter]
        have hh := strip t he x
        by_cases h : x = v
        · subst x; tauto
        · tauto
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · constructor
      · intro a ha b hb
        rcases Finset.mem_insert.mp ha with ha | ha <;>
          rcases Finset.mem_insert.mp hb with hb | hb
        · simp [ha, hb]
        · subst a
          exact fun h => (hsep b hb).2 ((hN b).mpr h)
        · subst b
          exact fun h => (hsep a ha).2 ((hN a).mpr h.symm)
        · exact ho a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert]
        have hh := hsep x
        tauto
    · obtain ⟨hjs, hji⟩ := mem_choices.mp hj
      have hit (x : V) (hx : x ∈ j) :
          x ∈ N ∧ ∀ y ∈ o, ¬ G.Adj x y := mem_available.mp (hjs hx)
      constructor
      · intro a ha b hb
        rcases Finset.mem_union.mp ha with ha | ha <;>
          rcases Finset.mem_union.mp hb with hb | hb
        · exact hji a ha b hb
        · exact (hit a ha).2 b hb
        · exact fun h => (hit b hb).2 a ha h.symm
        · exact ho a ha b hb
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
        have hh := hsep x
        have hn := fun hx : x ∈ j => (hit x hx).1
        tauto

noncomputable def score {V : Type*} [DecidableEq V] (D : ℝ) (v : V)
    (N t : Finset V) : ℝ :=
  (if v ∈ t then D else 0) + ((t ∩ N).card : ℝ)

theorem fiber_score {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N o : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (ho : Independent G o) (hsep : ∀ x ∈ o, x ≠ v ∧ x ∉ N)
    (D : ℝ) (hD : 1 ≤ D)
    (hm : ((available G N o).card : ℝ) * (choices G (available G N o)).card ≤
      12 * ∑ j ∈ choices G (available G N o), (j.card : ℝ)) :
    ((fiber G v N o).card : ℝ) * Real.log D ≤
      24 * ∑ t ∈ fiber G v N o, score D v N t := by
  let S := available G N o
  let F := choices G S
  have hv : v ∉ N := by rw [hN]; simp
  have hjN {j : Finset V} (hj : j ∈ F) {x : V} (hx : x ∈ j) : x ∈ N :=
    (mem_available.mp ((mem_choices.mp hj).1 hx)).1
  have restore (j : Finset V) (hj : j ∈ F) : (j ∪ o) ∩ N = j := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    have hn := fun hx : x ∈ j => hjN hj hx
    have hh := fun hx : x ∈ o => (hsep x hx).2
    tauto
  have hvj (j : Finset V) (hj : j ∈ F) : v ∉ j ∪ o := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hv (hjN hj h)
    · exact (hsep v h).1 rfl
  have hno : insert v o ∉ F.image (fun j => j ∪ o) := by
    intro h
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    apply hvj j hj
    rw [he]
    exact Finset.mem_insert_self _ _
  have hs (f : Finset V → ℝ) :
      ∑ t ∈ fiber G v N o, f t = f (insert v o) + ∑ j ∈ F, f (j ∪ o) := by
    rw [fiber_eq G v N o hN ho hsep, Finset.sum_insert hno, Finset.sum_image]
    intro a ha b hb hab
    rw [← restore a ha, ← restore b hb, hab]
  have hc : ((fiber G v N o).card : ℝ) = 1 + F.card := by
    simpa [nsmul_eq_mul] using hs (fun _ => (1 : ℝ))
  have hi : insert v o ∩ N = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false]
    rintro ⟨rfl | hx, hn⟩
    · exact hv hn
    · exact (hsep x hx).2 hn
  have hsi : score D v N (insert v o) = D := by simp [score, hi]
  have hsj (j : Finset V) (hj : j ∈ F) : score D v N (j ∪ o) = (j.card : ℝ) := by
    simp [score, hvj j hj, restore j hj]
  have he : ∅ ∈ F := mem_choices.mpr ⟨Finset.empty_subset _, by
    intro x hx
    exact (Finset.notMem_empty _ hx).elim⟩
  have h1 : 1 ≤ F.card := Finset.card_pos.mpr ⟨_, he⟩
  have hsub : F ⊆ S.powerset := fun _ hj => Finset.mem_powerset.mpr (mem_choices.mp hj).1
  have h2 : F.card ≤ 2 ^ S.card := by
    simpa only [Finset.card_powerset] using Finset.card_le_card hsub
  rw [hc, hs, hsi, Finset.sum_congr rfl hsj]
  exact local_score hD (by exact_mod_cast h1) (by exact_mod_cast h2) hm

theorem vertex_score {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (v : V) (N : Finset V) (hN : ∀ x, x ∈ N ↔ G.Adj v x)
    (D : ℝ) (hD : 1 ≤ D)
    (hm : ∀ o : Finset V, Independent G o → (∀ x ∈ o, x ≠ v ∧ x ∉ N) →
      ((available G N o).card : ℝ) * (choices G (available G N o)).card ≤
        12 * ∑ j ∈ choices G (available G N o), (j.card : ℝ)) :
    ((choices G Finset.univ).card : ℝ) * Real.log D ≤
      24 * ∑ t ∈ choices G Finset.univ, score D v N t := by
  have part (f : Finset V → ℝ) :
      ∑ o : Finset V, ∑ t ∈ fiber G v N o, f t = ∑ t ∈ choices G Finset.univ, f t := by
    simp only [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hall (o : Finset V) :
      ∑ _t ∈ fiber G v N o, Real.log D ≤ 24 * ∑ t ∈ fiber G v N o, score D v N t := by
    by_cases he : (fiber G v N o).Nonempty
    · obtain ⟨t, ht⟩ := he
      obtain ⟨hit, hdiff⟩ := mem_fiber.mp ht
      have hout (x : V) (hx : x ∈ o) : x ∈ t ∧ x ≠ v ∧ x ∉ N := by
        rw [← hdiff] at hx
        simpa [not_or] using hx
      have hi : Independent G o :=
        fun x hx y hy => hit x (hout x hx).1 y (hout y hy).1
      have hsep := fun x hx => (hout x hx).2
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        fiber_score G v N o hN hi hsep D hD (hm o hi hsep)
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun o _ => hall o)
  rw [← Finset.mul_sum, part, part] at hh
  simpa only [Finset.sum_const, nsmul_eq_mul] using hh

end Occupancy



end Problem
