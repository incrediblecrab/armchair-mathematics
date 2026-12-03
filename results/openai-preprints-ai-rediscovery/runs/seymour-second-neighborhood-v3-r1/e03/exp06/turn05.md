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
  simp only [secondNeighbors, sec, Finset.mem_filter, Finset.mem_univ, true_and, rel]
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
    let e : G ≃ G :=
      ⟨fun x => z-x, fun x => z-x, fun x => by abel, fun x => by abel⟩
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

end LayerTransfer
```
