```lean
namespace LayerTransfer

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

def rel (F : I → I → Finset G) (a b : I × G) : Prop :=
  b.2 - a.2 ∈ F a.1 b.1

noncomputable def sec (F : I → I → Finset G) (i j : I) : Finset G := by
  classical
  exact Finset.univ.filter (fun t : G =>
    (j,t) ≠ (i,0) ∧ t ∉ F i j ∧ ∃ k, ∃ d ∈ F i k, t-d ∈ F k j)

theorem first_iff (F : I → I → Finset G) (i j : I) (x z : G) :
    (j,z) ∈ firstNeighbors (rel F) (i,x) ↔ z-x ∈ F i j := by
  classical
  simp [firstNeighbors, rel]

theorem second_iff (F : I → I → Finset G) (i j : I) (x z : G) :
    (j,z) ∈ secondNeighbors (rel F) (i,x) ↔ z-x ∈ sec F i j := by
  classical
  rw [secondNeighbors, Finset.mem_filter, sec, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  change ((j,z) ≠ (i,x) ∧ z-x ∉ F i j ∧
    ∃ u : I × G, u.2-x ∈ F i u.1 ∧ z-u.2 ∈ F u.1 j) ↔ _
  have ed : ((j,z) ≠ (i,x)) ↔ ((j,z-x) ≠ (i,(0:G))) := by
    simp [Prod.ext_iff, sub_eq_zero]
  rw [ed]
  constructor
  · rintro ⟨hd, hn, ⟨k,u⟩, hu, hz⟩
    exact ⟨hd, hn, k, u-x, hu, by simpa only [sub_sub_sub_cancel_right] using hz⟩
  · rintro ⟨hd, hn, k, d, hd', hz⟩
    refine ⟨hd, hn, (k, d+x), by simpa using hd', ?_⟩
    change z - (d+x) ∈ F k j
    rwa [show z - (d+x) = z-x-d by abel]

theorem sum_over_translates (N : G → Finset (I × G)) (U : I → Finset G)
    (h : ∀ x j z, (j,z) ∈ N x ↔ z-x ∈ U j) (w : I × G → ℕ) :
    ∑ x, (N x).sum w = ∑ j, (U j).card * ∑ z : G, w (j,z) := by
  classical
  have expand (x : G) :
      (N x).sum w = ∑ p : I × G, if p.2-x ∈ U p.1 then w p else 0 := by
    have he : N x = Finset.univ.filter (fun p : I × G => p.2-x ∈ U p.1) := by
      ext ⟨j,z⟩
      simp [h]
    rw [he, Finset.sum_filter]
  have count (j : I) (z : G) :
      (∑ x : G, if z-x ∈ U j then w (j,z) else 0) = (U j).card * w (j,z) := by
    let e : G ≃ G := ⟨fun x => z-x, fun x => z-x,
      fun x => by change z-(z-x) = x; abel,
      fun x => by change z-(z-x) = x; abel⟩
    calc
      _ = ∑ t : G, if t ∈ U j then w (j,z) else 0 :=
        e.sum_comp (fun t => if t ∈ U j then w (j,z) else 0)
      _ = _ := by rw [← Finset.sum_filter]; simp
  simp_rw [expand]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp_rw [count, Finset.mul_sum]

theorem weighted_at_layer (F : I → I → Finset G) (w : I × G → ℕ) (i : I)
    (h : (∑ j, (F i j).card * ∑ z : G, w (j,z)) ≤
      ∑ j, (sec F i j).card * ∑ z : G, w (j,z)) :
    ∃ x : G, (firstNeighbors (rel F) (i,x)).sum w ≤
      (secondNeighbors (rel F) (i,x)).sum w := by
  classical
  rw [← sum_over_translates (fun x => firstNeighbors (rel F) (i,x)) (F i)
    (fun x j z => first_iff F i j x z) w,
    ← sum_over_translates (fun x => secondNeighbors (rel F) (i,x)) (sec F i)
    (fun x j z => second_iff F i j x z) w] at h
  by_contra! hbad
  exact (not_lt_of_ge h) (Finset.sum_lt_sum (fun x _ => (hbad x).le)
    ⟨0, Finset.mem_univ _, hbad 0⟩)

theorem two_steps {F : I → I → Finset G}
    (hor : ∀ i j, ∀ d ∈ F i j, -d ∉ F j i)
    {i k j : I} {d e : G} (hd : d ∈ F i k) (he : e ∈ F k j)
    (hn : d + e ∉ F i j) : d + e ∈ sec F i j := by
  classical
  rw [sec, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, hn, k, d, hd, ?_⟩
  · intro hh
    have hji : j = i := congrArg Prod.fst hh
    have hde : d+e = 0 := congrArg Prod.snd hh
    subst j
    have h : e = -d := by
      calc
        e = (d+e)-d := by abel
        _ = -d := by rw [hde, zero_sub]
    exact hor i k _ hd (h ▸ he)
  · rwa [show d+e-d = e by abel]

variable [DecidableEq I] [Nonempty I]

theorem good_from_budget (F : I → I → Finset G) (n : ℕ)
    (hdiag : ∀ i, F i i = ∅)
    (hn : ∀ i j, i ≠ j → (F i j).card = n)
    (hb : ∀ i, ∑ j ∈ Finset.univ.erase i, (n - (sec F i j).card) ≤ (sec F i i).card)
    (w : I × G → ℕ) :
    ∃ v, (firstNeighbors (rel F) v).sum w ≤ (secondNeighbors (rel F) v).sum w := by
  classical
  let W (j : I) := ∑ z : G, w (j,z)
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I) W
    Finset.univ_nonempty
  let S := (Finset.univ : Finset I).erase i
  have row : (∑ j ∈ S, (F i j).card * W j) ≤
      (sec F i i).card * W i + ∑ j ∈ S, (sec F i j).card * W j := by
    calc
      _ ≤ ∑ j ∈ S, ((n - (sec F i j).card) * W i + (sec F i j).card * W j) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hn i j (Ne.symm (Finset.mem_erase.mp hj).1)]
        have hh : n ≤ n - (sec F i j).card + (sec F i j).card := by omega
        calc
          _ ≤ (n - (sec F i j).card + (sec F i j).card) * W j :=
            Nat.mul_le_mul_right _ hh
          _ ≤ _ := by
            rw [Nat.add_mul]
            exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hmax j (Finset.mem_univ _))) _
      _ = (∑ j ∈ S, (n - (sec F i j).card)) * W i + ∑ j ∈ S, (sec F i j).card * W j := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hb i)) _
  have splitSum (g : I → ℕ) : (∑ j, g j) = g i + ∑ j ∈ S, g j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hh : (∑ j, (F i j).card * W j) ≤ ∑ j, (sec F i j).card * W j := by
    rw [splitSum (fun j => (F i j).card * W j), splitSum (fun j => (sec F i j).card * W j)]
    simpa only [hdiag, Finset.card_empty, zero_mul, zero_add] using row
  obtain ⟨x,hx⟩ := weighted_at_layer F w i hh
  exact ⟨(i,x),hx⟩

def single (d : I → I → G) (i j : I) : Finset G :=
  if i = j then ∅ else {d i j}

theorem singleton_weighted (d : I → I → G)
    (hor : ∀ i j, i ≠ j → -d i j ≠ d j i) (w : I × G → ℕ) :
    ∃ v, (firstNeighbors (rel (single d)) v).sum w ≤
      (secondNeighbors (rel (single d)) v).sum w := by
  classical
  let F := single d
  have hd {i j : I} (h : i ≠ j) : d i j ∈ F i j := by simp [F, single, h]
  have hF : ∀ i j, ∀ x ∈ F i j, -x ∉ F j i := by
    intro i j x hx
    by_cases h : i = j
    · simp [F, single, h] at hx
    · simp only [F, single, if_neg h, Finset.mem_singleton] at hx
      simpa only [F, single, if_neg (Ne.symm h), Finset.mem_singleton, hx] using hor i j h
  apply good_from_budget F 1 (fun i => by simp [F, single])
    (fun i j h => by simp [F, single, h]) _ w
  intro i
  let S := (Finset.univ : Finset I).erase i
  let B := S.filter (fun j => (sec F i j).card = 0)
  have off {k : I} (hk : k ∈ B) : k ≠ i :=
    (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
  have force {k j : I} (hk : k ∈ B) (hj : j ∈ B) (hkj : k ≠ j) :
      d i k + d k j = d i j := by
    by_contra h
    have hmem := two_steps hF (hd (Ne.symm (off hk))) (hd hkj)
      (by simpa only [F, single, if_neg (Ne.symm (off hj)), Finset.mem_singleton] using h)
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    have hzero : (sec F i j).card = 0 := (Finset.mem_filter.mp hj).2
    omega
  have hc : B.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro k hk j hj
    by_contra hkj
    apply hor k j hkj
    calc
      -d k j = d i k - (d i k + d k j) := by abel
      _ = d i k - d i j := by rw [force hk hj hkj]
      _ = (d i j + d j k) - d i j := by rw [force hj hk (Ne.symm hkj)]
      _ = d j k := by abel
  calc
    _ = ∑ j ∈ S, if (sec F i j).card = 0 then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> omega
    _ = B.card := by rw [← Finset.sum_filter]; simp [B]
    _ ≤ _ := by
      rcases B.eq_empty_or_nonempty with h | ⟨k,hk⟩
      · simp [h]
      · have hmem := two_steps hF (hd (Ne.symm (off hk))) (hd (off hk))
          (by simp [F, single])
        exact hc.trans (Finset.card_pos.mpr ⟨_,hmem⟩)

end LayerTransfer
```
