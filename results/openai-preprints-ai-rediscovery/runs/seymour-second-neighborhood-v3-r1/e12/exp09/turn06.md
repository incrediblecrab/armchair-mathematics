```lean
namespace JointCertificate

open Matrix _root_.Problem.Problem

variable {V : Type} [Fintype V]

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ :=
  fun i j => (signedNeighbor r i j : ℚ)

def Strict (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ j, 0 < w j) ∧ ∀ i, 0 < (mat r *ᵥ w) i

private theorem cover_mem (r : V → V → Prop) (U : Finset V) (j : V) :
    j ∈ PrivateCut.cover r U ↔ j ∈ U ∨ ∃ t ∈ U, r t j := by
  classical
  simp [PrivateCut.cover, firstNeighbors]

private theorem score_eq (r : V → V → Prop) (hr : IsOriented r) (z : V → ℚ) (i : V) :
    (mat r *ᵥ z) i =
      2 * (firstNeighbors r i).sum z - (PrivateCut.cover r (firstNeighbors r i)).sum z := by
  classical
  have ind (U : Finset V) : (∑ j : V, if j ∈ U then z j else 0) = U.sum z := by
    have hf : Finset.univ.filter (fun j => j ∈ U) = U := by ext; simp
    rw [← Finset.sum_filter, hf]
  have term (j : V) : mat r i j * z j =
      2 * (if j ∈ firstNeighbors r i then z j else 0) -
        (if j ∈ PrivateCut.cover r (firstNeighbors r i) then z j else 0) := by
    have hcov : j ∈ PrivateCut.cover r (firstNeighbors r i) ↔
        r i j ∨ ∃ t, r i t ∧ r t j := by
      rw [cover_mem]
      simp [firstNeighbors]
    simp only [hcov]
    simp only [mat, signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases ha : r i j
    · simp [ha] <;> ring
    by_cases hp : ∃ t, r i t ∧ r t j
    · have hn : j ≠ i := by
        rintro rfl
        obtain ⟨t, hit, hti⟩ := hp
        exact hr.asymmetric hit hti
      simp [ha, hp, hn]
    · simp [ha, hp]
  change (∑ j, mat r i j * z j) = _
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ind, ind]

variable [DecidableEq V]

def Prunes (r : V → V → Prop) (B : V → V → ℚ) : Prop :=
  ∀ i (T : Finset V), T.Nonempty → T ⊆ firstNeighbors r i → ∀ k,
    (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i) \
        PrivateCut.cover r (firstNeighbors r i \ T), B j k ≤
      2 * ∑ u ∈ T, B u k

private theorem prunes_of_proper (r : V → V → Prop) (B : V → V → ℚ)
    (full : ∀ i k, (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i), B j k =
      2 * ∑ j ∈ firstNeighbors r i, B j k)
    (proper : ∀ i (U : Finset V), U ⊆ firstNeighbors r i → U ≠ firstNeighbors r i →
      ∀ k, 2 * ∑ j ∈ U, B j k ≤ ∑ j ∈ PrivateCut.cover r U, B j k) :
    Prunes r B := by
  classical
  intro i T hne hT k
  let F := firstNeighbors r i
  let U := F \ T
  have hUF : U ⊆ F := Finset.sdiff_subset
  have hne' : U ≠ F := by
    obtain ⟨t, ht⟩ := hne
    intro he
    have hu : t ∈ U := he.symm ▸ hT ht
    exact (Finset.mem_sdiff.mp hu).2 ht
  have hc : PrivateCut.cover r U ⊆ PrivateCut.cover r F := by
    intro j hj
    rw [cover_mem] at hj ⊢
    rcases hj with hj | ⟨t, ht, hj⟩
    · exact Or.inl (hUF hj)
    · exact Or.inr ⟨t, hUF ht, hj⟩
  have h₁ := Finset.sum_sdiff (f := fun j => B j k) hc
  have h₂ := Finset.sum_sdiff (f := fun j => B j k) hT
  have h₃ := proper i U hUF hne' k
  have h₄ := full i k
  dsimp only [U, F] at h₁ h₃
  linarith only [h₁, h₂, h₃, h₄]

set_option maxHeartbeats 800000 in
theorem minimum_arc_prunes (r : V → V → Prop) (hr : IsOriented r)
    (strict : Strict r)
    (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k) :
    Prunes r B := by
  classical
  have col (k a : V) : (mat r *ᵥ (fun t => B t k)) a =
      if a = k then 1 else 0 := by
    change (mat r * B) a k = _
    rw [hMB, Matrix.one_apply]
  apply prunes_of_proper
  · intro i k
    have h := col k i
    rw [score_eq r hr] at h
    linarith only [h]
  · intro i U hUF hne k
    by_contra! hbad
    let s (a b : V) := r a b ∧ (a ≠ i ∨ b ∈ U)
    have sub (a b : V) (hab : s a b) : r a b := hab.1
    have hs : IsOriented s :=
      ⟨fun a haa => hr.loopless a haa.1,
        fun {a b} hab hba => hr.asymmetric hab.1 hba.1⟩
    have hF : firstNeighbors s i = U := by
      ext t
      simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        exact ht.2.resolve_left (fun h => h rfl)
      · intro ht
        exact ⟨by simpa [firstNeighbors] using hUF ht, Or.inr ht⟩
    have hF' (a : V) (ha : a ≠ i) : firstNeighbors s a = firstNeighbors r a := by
      ext t
      simp [firstNeighbors, s, ha]
    have missing : ∃ a b, r a b ∧ ¬ s a b := by
      by_contra! hall
      apply hne
      refine Finset.Subset.antisymm hUF ?_
      intro t ht
      rw [← hF]
      simpa [firstNeighbors] using hall i t (by simpa [firstNeighbors] using ht)
    have cov (A : Finset V) : PrivateCut.cover s A ⊆ PrivateCut.cover r A := by
      intro t ht
      rw [cover_mem] at ht ⊢
      rcases ht with h | ⟨u, hu, hut⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, sub u t hut⟩
    have bound (a : V) (z : V → ℚ) (hz : ∀ j, 0 ≤ z j) :
        2 * (firstNeighbors s a).sum z - (PrivateCut.cover r (firstNeighbors s a)).sum z ≤
          (mat s *ᵥ z) a := by
      rw [score_eq s hs]
      exact sub_le_sub_left
        (Finset.sum_le_sum_of_subset_of_nonneg (cov _) (fun j _ _ => hz j)) _
    have away (a : V) (ha : a ≠ i) (z : V → ℚ) (hz : ∀ j, 0 ≤ z j) :
        (mat r *ᵥ z) a ≤ (mat s *ᵥ z) a := by
      have h := bound a z hz
      rwa [hF' a ha, ← score_eq r hr] at h
    let v : V → ℚ := fun t => B t k
    have hv (t : V) : 0 ≤ v t := hB t k
    have hon : 0 < (mat s *ᵥ v) i := by
      have h := bound i v hv
      rw [hF] at h
      exact (sub_pos.mpr hbad).trans_le h
    obtain ⟨w, hw, hgw⟩ := strict
    let c := (|(mat s *ᵥ w) i| + 1) / (mat s *ᵥ v) i
    have hc : 0 ≤ c := div_nonneg (by positivity) hon.le
    let x (t : V) := w t + c * v t
    have value (a : V) : (mat s *ᵥ x) a = (mat s *ᵥ w) a + c * (mat s *ᵥ v) a := by
      change (∑ j, mat s a j * (w j + c * v j)) =
        (∑ j, mat s a j * w j) + c * (∑ j, mat s a j * v j)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    apply minimal s sub missing
    refine ⟨x, fun j => add_pos_of_pos_of_nonneg (hw j) (mul_nonneg hc (hv j)), fun a => ?_⟩
    rw [value]
    by_cases ha : a = i
    · subst a
      have he : c * (mat s *ᵥ v) i = |(mat s *ᵥ w) i| + 1 := div_mul_cancel₀ _ hon.ne'
      rw [he]
      linarith only [neg_le_abs ((mat s *ᵥ w) i)]
    · have hzero : 0 ≤ (mat r *ᵥ v) a := by
        change 0 ≤ (mat r *ᵥ (fun t => B t k)) a
        rw [col]
        split <;> norm_num
      exact add_pos_of_pos_of_nonneg
        ((hgw a).trans_le (away a ha w (fun t => (hw t).le)))
        (mul_nonneg hc (hzero.trans (away a ha v hv)))

private theorem singleton_cut {r : V → V → Prop} {B : V → V → ℚ}
    (cut : Prunes r B) (i d : V) (hid : r i d) (k : V) :
    (if i = k then (1 : ℚ) else 0) + ∑ j ∈ PrivateCut.lost r i d, B j k ≤
      2 * B d k := by
  classical
  have hd : d ∈ firstNeighbors r i := by simpa [firstNeighbors] using hid
  have h := cut i {d} (by simp) (Finset.singleton_subset_iff.mpr hd) k
  have eq : PrivateCut.lost r i d =
      PrivateCut.cover r (firstNeighbors r i) \
      PrivateCut.cover r (firstNeighbors r i \ {d}) := by
    ext j
    simp only [PrivateCut.lost, PrivateCut.cover, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_erase, Finset.mem_singleton, and_comm]
  rw [eq]
  simpa only [Finset.sum_singleton] using h

noncomputable def losses (r : V → V → Prop) (i d e : V) : Finset V := by
  classical
  exact (secondNeighbors r i).filter fun j =>
    j ≠ d ∧ j ≠ e ∧ ∀ t, r i t → r t j → t = d ∨ t = e

private theorem forced_owner {r : V → V → Prop} {i j d e : V}
    (noPrivate : ∀ a, r a e → PrivateCut.priv r a e = ∅)
    (hje : j ≠ e) (hij : ¬ r i j) (path : ∃ t, r i t ∧ r t j)
    (owners : ∀ t, r i t → r t j → t = d ∨ t = e) :
    r i d ∧ r d j := by
  classical
  by_contra hn
  have uniqueE (t : V) (hit : r i t) (htj : r t j) : t = e := by
    rcases owners t hit htj with h | h
    · subst t
      exact (hn ⟨hit, htj⟩).elim
    · exact h
  obtain ⟨t, hit, htj⟩ := path
  have et := uniqueE t hit htj
  have hie : r i e := et ▸ hit
  have hej : r e j := et ▸ htj
  have hm := (PrivateCut.mem_priv r i e j hie).mpr ⟨hje, hij, hej, uniqueE⟩
  simp [noPrivate i hie] at hm

theorem joint_loss_bound {r : V → V → Prop} {B : V → V → ℚ}
    (hB : ∀ j k, 0 ≤ B j k) (cut : Prunes r B)
    (i d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0) :
    ((losses r i d e).card : ℚ) ≤ 4 * min (B d e) (B e d) := by
  classical
  have single := singleton_cut cut
  have emptyPriv (v : V) (hv : B v v = 0) (a : V) (hav : r a v) :
      PrivateCut.priv r a v = ∅ := by
    apply Finset.card_eq_zero.mp
    have h := PrivateCut.card_budget r B hB single a v hav
    rw [hv, mul_zero] at h
    exact_mod_cast (le_antisymm h (by positivity))
  let L := losses r i d e
  change (L.card : ℚ) ≤ _
  by_cases hem : L = ∅
  · simpa [hem] using
      (mul_nonneg (show (0 : ℚ) ≤ 4 by norm_num) (le_min (hB d e) (hB e d)))
  have data (j : V) (hj : j ∈ L) :
      ¬ r i j ∧ (∀ t, r i t → r t j → t = d ∨ t = e) ∧
      (r i d ∧ r d j) ∧ (r i e ∧ r e j) := by
    change j ∈ losses r i d e at hj
    simp only [losses, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨⟨_, hn, hp⟩, hjd, hje, ho⟩ := hj
    exact ⟨hn, ho, forced_owner (emptyPriv e hee) hje hn hp ho,
      forced_owner (emptyPriv d hdd) hjd hn hp (fun t ha hb => (ho t ha hb).symm)⟩
  obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hem
  let F := firstNeighbors r i
  let T : Finset V := {d, e}
  have memF (u : V) : u ∈ F ↔ r i u := by simp [F, firstNeighbors]
  have sub : T ⊆ F := by
    intro t ht
    have h := data j₀ hj₀
    rcases (show t = d ∨ t = e by simpa [T] using ht) with htd | hte
    · exact htd ▸ (memF d).mpr h.2.2.1.1
    · exact hte ▸ (memF e).mpr h.2.2.2.1
  have hL : L ⊆ PrivateCut.cover r F \ PrivateCut.cover r (F \ T) := by
    intro j hj
    obtain ⟨hn, ho, ⟨hid, hdj⟩, _⟩ := data j hj
    refine Finset.mem_sdiff.mpr ⟨(cover_mem r F j).mpr (Or.inr ⟨d, (memF d).mpr hid, hdj⟩), ?_⟩
    intro hc
    rcases (cover_mem r (F \ T) j).mp hc with h | ⟨t, ht, htj⟩
    · exact hn ((memF j).mp (Finset.mem_sdiff.mp h).1)
    · obtain ⟨htF, htT⟩ := Finset.mem_sdiff.mp ht
      exact htT (by simpa [T] using ho t ((memF t).mp htF) htj)
  have upper (k : V) : ∑ j ∈ L, B j k ≤ 2 * (B d k + B e k) := by
    have h := cut i T (by simp [T]) sub k
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hL (fun j _ _ => hB j k)
    have hδ : (0 : ℚ) ≤ (if i = k then 1 else 0) := by split <;> norm_num
    change _ + (∑ j ∈ PrivateCut.cover r F \ PrivateCut.cover r (F \ T), B j k) ≤ _ at h
    rw [show (∑ j ∈ T, B j k) = B d k + B e k by simp [T, hde]] at h
    linarith only [hs, h, hδ]
  have lower (k : V) (hk : ∀ j ∈ L, r k j) :
      (L.card : ℚ) ≤ 2 * ∑ j ∈ L, B j k := by
    have step (j : V) (hj : j ∈ L) : (1 : ℚ) ≤ 2 * B j k := by
      have hh : 1 + ∑ t ∈ PrivateCut.lost r k j, B t k ≤ 2 * B j k := by
        simpa using single k j (hk j hj) k
      linarith only [hh, Finset.sum_nonneg (s := PrivateCut.lost r k j) (fun t _ => hB t k)]
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      using Finset.sum_le_sum step
  have hd := lower d (fun j hj => (data j hj).2.2.1.2)
  have he := lower e (fun j hj => (data j hj).2.2.2.2)
  have ud := upper d
  have ue := upper e
  rw [hdd] at ud
  rw [hee] at ue
  rcases le_total (B d e) (B e d) with h | h
  · rw [min_eq_left h]
    linarith
  · rw [min_eq_right h]
    linarith

abbrev Survivor {X : Type} (d e : X) := {t : X // t ≠ d ∧ t ≠ e}

theorem second_after_pair (r : V → V → Prop) (d e : V) (i j : Survivor d e) :
    j ∈ secondNeighbors (fun a b : Survivor d e => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val ∧ j.val ∉ losses r i.val d e := by
  classical
  simp only [losses, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hn, t, hit, htj⟩
    have old : j.val ≠ i.val ∧ ¬ r i.val j.val ∧ ∃ u, r i.val u ∧ r u j.val :=
      ⟨fun h => hne (Subtype.ext h), hn, t.val, hit, htj⟩
    refine ⟨old, ?_⟩
    rintro ⟨_, _, _, hall⟩
    exact (hall t.val hit htj).elim t.property.1 t.property.2
  · rintro ⟨old, hl⟩
    refine ⟨fun h => old.1 (congrArg Subtype.val h), old.2.1, ?_⟩
    by_contra hn
    apply hl
    refine ⟨old, j.property.1, j.property.2, fun t hit htj => ?_⟩
    by_cases h : t = d
    · exact Or.inl h
    · apply Or.inr
      by_contra he
      exact hn ⟨⟨t, h, he⟩, hit, htj⟩

abbrev survivingBlock (M : Matrix V V ℚ) (d e : V) :
    Matrix (Survivor d e) (Survivor d e) ℚ :=
  M.submatrix Subtype.val Subtype.val

private def pairEquiv (d e : V) (hde : d ≠ e) : (Fin 2 ⊕ Survivor d e) ≃ V where
  toFun
    | .inl k => if k = 0 then d else e
    | .inr t => t.val
  invFun x := if a : x = d then Sum.inl 0 else
    if b : x = e then Sum.inl 1 else Sum.inr ⟨x, a, b⟩
  left_inv := by
    rintro (k | t)
    · fin_cases k <;> simp [Ne.symm hde]
    · simp [t.property.1, t.property.2]
  right_inv := by
    intro x
    by_cases hd : x = d
    · subst x
      simp
    · by_cases he : x = e
      · subst x
        simp [hd]
      · simp [hd, he]

private theorem jacobi_blocks {D H : Type} [Fintype D] [Fintype H] [DecidableEq D] [DecidableEq H]
    (M B : Matrix (D ⊕ H) (D ⊕ H) ℚ) (hMB : M * B = 1) :
    (M.submatrix Sum.inr Sum.inr).det = M.det * (B.submatrix Sum.inl Sum.inl).det := by
  let T : Matrix (D ⊕ H) (D ⊕ H) ℚ := Matrix.fromBlocks 1 0
    (M.submatrix Sum.inr Sum.inl) (M.submatrix Sum.inr Sum.inr)
  have hTB : T * B = Matrix.fromBlocks (B.submatrix Sum.inl Sum.inl)
        (B.submatrix Sum.inl Sum.inr) 0 1 := by
    ext i j
    cases i with
    | inl a =>
      have row : T (Sum.inl a) = (1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) (Sum.inl a) := by
        funext k
        cases k <;> simp [T, Matrix.fromBlocks, Matrix.one_apply]
      change (∑ k, T (Sum.inl a) k * B k j) = _
      rw [row]
      change ((1 : Matrix (D ⊕ H) (D ⊕ H) ℚ) * B) (Sum.inl a) j = _
      rw [one_mul]
      cases j <;> rfl
    | inr b =>
      have row : T (Sum.inr b) = M (Sum.inr b) := by
        funext k
        cases k <;> rfl
      change (∑ k, T (Sum.inr b) k * B k j) = _
      rw [row]
      change (M * B) (Sum.inr b) j = _
      rw [hMB]
      cases j <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  have hd := congrArg Matrix.det hTB
  rw [Matrix.det_mul, show T.det = (M.submatrix Sum.inr Sum.inr).det by
    simp [T, Matrix.det_fromBlocks_zero₁₂], Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one] at hd
  have hinv := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hinv
  calc
    _ = ((M.submatrix Sum.inr Sum.inr).det * B.det) * M.det := by
      rw [mul_assoc, mul_comm B.det M.det, hinv, mul_one]
    _ = _ := by rw [hd, mul_comm]

theorem jacobi_pair (M B : Matrix V V ℚ) (hMB : M * B = 1)
    (d e : V) (hde : d ≠ e) :
    (survivingBlock M d e).det = M.det * (B d d * B e e - B d e * B e d) := by
  let f := pairEquiv d e hde
  let A := M.submatrix f f
  let C := B.submatrix f f
  have hinv : A * C = 1 := by
    ext x y
    calc
      _ = (M * B) (f x) (f y) :=
        f.sum_comp (fun k => M (f x) k * B k (f y))
      _ = _ := by rw [hMB]; simp [Matrix.one_apply]
  have hA : A.det = M.det := Matrix.det_submatrix_equiv_self f M
  have hC : (C.submatrix Sum.inl Sum.inl).det =
      B d d * B e e - B d e * B e d := by rw [Matrix.det_fin_two]; rfl
  change (A.submatrix Sum.inr Sum.inr).det = _
  rw [jacobi_blocks A C hinv, hA, hC]

theorem minimum_arc_pair (r : V → V → Prop) (hr : IsOriented r) (strict : Strict r)
    (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k)
    (d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0) :
    let M := mat r
    let D := -16 * (survivingBlock M d e).det / M.det
    (∀ i, ((losses r i d e).card : ℚ) ≤ 4 * min (B d e) (B e d)) ∧
    (∀ i, ((losses r i d e).card : ℚ) ^ 2 ≤ D) ∧
    (D < 1 → ∀ i j : Survivor d e,
      j ∈ secondNeighbors (fun a b : Survivor d e => r a.val b.val) i ↔
        j.val ∈ secondNeighbors r i.val) := by
  let M := mat r
  let D := -16 * (survivingBlock M d e).det / M.det
  change _ ∧ (∀ i, ((losses r i d e).card : ℚ) ^ 2 ≤ D) ∧ (D < 1 → _)
  have cut := minimum_arc_prunes r hr strict minimal B hMB hB
  have hb (i : V) := joint_loss_bound hB cut i d e hde hdd hee
  have hi := congrArg Matrix.det hMB
  rw [Matrix.det_mul, Matrix.det_one] at hi
  have hn : M.det ≠ 0 := by
    intro h
    change M.det * B.det = 1 at hi
    simp [h] at hi
  have heq : D = (4 * B d e) * (4 * B e d) := by
    dsimp only [D]
    rw [jacobi_pair M B hMB d e hde, hdd, hee]
    field_simp [hn] <;> ring
  have sq (i : V) : ((losses r i d e).card : ℚ) ^ 2 ≤ D := by
    have h₁ := (hb i).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num))
    have h₂ := (hb i).trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num))
    rw [heq, pow_two]
    exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
  refine ⟨hb, sq, ?_⟩
  intro hsmall i j
  have empty : losses r i.val d e = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra hn'
    have hc : 1 ≤ (losses r i.val d e).card := Nat.one_le_iff_ne_zero.mpr hn'
    have hc' : (1 : ℚ) ≤ ((losses r i.val d e).card : ℚ) := by exact_mod_cast hc
    have hs : (1 : ℚ) ≤ ((losses r i.val d e).card : ℚ) ^ 2 := by
      simpa [pow_two] using (mul_le_mul hc' hc' (by norm_num) (by positivity))
    exact hsmall.not_ge (hs.trans (sq i.val))
  rw [second_after_pair, empty]
  simp

theorem singular_pair_preserves_seconds (r : V → V → Prop) (hr : IsOriented r)
    (strict : Strict r) (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k)
    (d e : V) (hde : d ≠ e) (hdd : B d d = 0) (hee : B e e = 0)
    (hs : (survivingBlock (mat r) d e).det = 0) (i j : Survivor d e) :
    j ∈ secondNeighbors (fun a b : Survivor d e => r a.val b.val) i ↔
      j.val ∈ secondNeighbors r i.val :=
  (minimum_arc_pair r hr strict minimal B hMB hB d e hde hdd hee).2.2
    (by simp [hs]) i j

end JointCertificate
```
