```lean
namespace FourCycleScore

def pairTerm (u v : ℤ) (q : Fin 4) : ℤ :=
  if q = 0 then 4*u + 2*v else if q = 1 then 0
  else if q = 2 then -2*v else -4*u + 2*v

def uniformAmp {I : Type*} [Fintype I] (a c : ℤ) (u v : I → ℤ)
    (s : I → Fin 4) : ℤ :=
  a + c + ∑ i, pairTerm (u i) (v i) (s i)

theorem change_one {I : Type*} [Fintype I] [DecidableEq I]
    (a c : ℤ) (u v : I → ℤ) (j : I) (q : Fin 4) :
    uniformAmp a c u v (fun i => if i = j then q else 0) -
      uniformAmp a c u v (fun _ => 0) =
    pairTerm (u j) (v j) q - pairTerm (u j) (v j) 0 := by
  have he (i : I) :
      pairTerm (u i) (v i) (if i = j then q else 0) - pairTerm (u i) (v i) 0 =
      if i = j then pairTerm (u j) (v j) q - pairTerm (u j) (v j) 0 else 0 := by
    by_cases h : i = j <;> simp [h]
  calc
    _ = ∑ i, (pairTerm (u i) (v i) (if i = j then q else 0) -
        pairTerm (u i) (v i) 0) := by
      rw [Finset.sum_sub_distrib]
      unfold uniformAmp
      ring
    _ = _ := by simp_rw [he]; simp

theorem zero_anchor {I : Type*} [Fintype I] (a c : ℤ) (u v : I → ℤ)
    (hz : uniformAmp a c u v (fun _ => 0) = 0)
    (hb : ∀ s, |uniformAmp a c u v s| ≤ 3) :
    ∀ s, uniformAmp a c u v s = 0 := by
  classical
  have hc (i : I) : u i = 0 ∧ v i = 0 := by
    have H (q : Fin 4) := change_one a c u v i q
    simp only [hz, sub_zero] at H
    have h2 := abs_le.mp (hb (fun j => if j = i then 2 else 0))
    have h3 := abs_le.mp (hb (fun j => if j = i then 3 else 0))
    rw [H 2] at h2
    rw [H 3] at h3
    norm_num [pairTerm] at h2 h3
    omega
  have hp (i : I) (q : Fin 4) : pairTerm (u i) (v i) q = 0 := by
    simp [pairTerm, (hc i).1, (hc i).2]
  intro s
  simpa only [uniformAmp, hp, Finset.sum_const_zero, add_zero] using hz

theorem unique_anchor {I : Type*} [Fintype I] (d : I → ℤ)
    (h : ∀ i, 2 ∣ d i) (hb : ∑ i, |d i| ≤ 3)
    {i j : I} (hi : d i ≠ 0) (hj : d j ≠ 0) : i = j := by
  classical
  by_contra hn
  have hp : ∑ k ∈ ({i,j} : Finset I), |d k| ≤ ∑ k, |d k| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
  simp [hn] at hp
  have lower (k : I) (hk : d k ≠ 0) : 2 ≤ |d k| := by
    obtain ⟨m, hm⟩ := h k
    rcases le_total 0 (d k) with hh | hh
    · rw [abs_of_nonneg hh]; omega
    · rw [abs_of_nonpos hh]; omega
  linarith [lower i hi, lower j hj]

theorem one_visible {I J : Type*} [Fintype I] [Nonempty I] [Fintype J]
    (a c : I → ℤ) (u v : I → J → ℤ)
    (hone : ∀ i, 2 ∣ a i - c i + ∑ j, pairTerm (u i j) (v i j) 0)
    (hshape : ∀ i s, |uniformAmp (a i) (c i) (u i) (v i) s| ≤ 3)
    (hall : ∑ i, |uniformAmp (a i) (c i) (u i) (v i) (fun _ => 0)| ≤ 3) :
    ∃ e : I, ∀ i, i ≠ e → ∀ s, uniformAmp (a i) (c i) (u i) (v i) s = 0 := by
  classical
  let d (i : I) := uniformAmp (a i) (c i) (u i) (v i) (fun _ => 0)
  have he (i : I) : 2 ∣ d i := by
    obtain ⟨k, hk⟩ := hone i
    refine ⟨k + c i, ?_⟩
    change a i + c i + (∑ j, pairTerm (u i j) (v i j) 0) = 2 * (k + c i)
    omega
  by_cases hx : ∃ i, d i ≠ 0
  · obtain ⟨e, hne⟩ := hx
    refine ⟨e, fun i hi => zero_anchor _ _ _ _ ?_ (hshape i)⟩
    change d i = 0
    by_contra hn
    exact hi (unique_anchor d he hall hn hne)
  · refine ⟨Classical.arbitrary I, fun i _ => zero_anchor _ _ _ _ ?_ (hshape i)⟩
    change d i = 0
    exact not_not.mp (fun hn => hx ⟨i, hn⟩)

end FourCycleScore
```
