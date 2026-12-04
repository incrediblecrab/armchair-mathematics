```lean
namespace UnbalancedSix

theorem surviving_profiles (q0 q1 q2 : ℕ) (hs : 3*q0 + 2*q1 + q2 = 40)
    (ha : 5*q1 + 8*q2 < 300 → 31824*q0 + 18564*q1 + 8568*q2 ≤ 346104)
    (hb : 300 ≤ 5*q1 + 8*q2 → 75582*q0 + 50388*q1 + 27132*q2 ≤ 1081575) :
    (q0 = 0 ∧ q1 = 1 ∧ q2 = 38) ∨ (q0 = 0 ∧ q1 = 2 ∧ q2 = 36) := by
  by_cases h : 5*q1 + 8*q2 < 300
  · have hh := ha h
    have hz : q0 = 0 := by omega
    subst q0
    right
    omega
  · have hh := hb (by omega)
    have hz : q0 = 0 := by omega
    subst q0
    left
    omega

theorem one_minus_profile (holes pinned free : ℕ) (hs : holes ≤ 171)
    (hcount : holes + 27132*pinned + 8568*free = 346104) : False := by
  omega

private theorem bits {α : Type*} (U : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ x ∈ U, if p x then (1 : ℕ) else 0) = (U.filter p).card := by
  simp [← Finset.sum_filter]

theorem two_minus_profile (H : Finset (Finset (Fin 24)))
    (hs : ∀ s ∈ H, s.card = 7) (hm : H.card = 528)
    (hc : ∀ i : Fin 24, ∃ k : ℕ, (H.filter fun s => i ∈ s).card + 476*k = 100947) :
    False := by
  classical
  let d (i : Fin 24) := (H.filter fun s => i ∈ s).card
  let T := Finset.univ.filter fun i : Fin 24 => d i = 511
  have dich (i : Fin 24) : d i = 35 ∨ d i = 511 := by
    obtain ⟨k,hk⟩ := hc i
    change d i + 476*k = 100947 at hk
    have ub : d i ≤ H.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have layer (s : Finset (Fin 24)) (c : ℕ) :
      (∑ i : Fin 24, if i ∈ s then c else 0) = s.card * c := by
    have he : (Finset.univ.filter fun i : Fin 24 => i ∈ s) = s := by ext; simp
    simp [← Finset.sum_filter, he]
  have sum₁ : (∑ i, d i) = 3696 := calc
    _ = ∑ i : Fin 24, ∑ s ∈ H, if i ∈ s then 1 else 0 := by simp only [bits, d]
    _ = ∑ s ∈ H, ∑ i : Fin 24, if i ∈ s then 1 else 0 := Finset.sum_comm
    _ = ∑ _s ∈ H, 7 := Finset.sum_congr rfl fun s hh => by rw [layer, mul_one, hs s hh]
    _ = _ := by simp [hm]
  have decomp (i : Fin 24) : d i = 35 + (if i ∈ T then 476 else 0) := by
    rcases dich i with h | h <;> simp [T,h]
  have sum₂ : (∑ i, d i) = 840 + T.card * 476 := calc
    _ = ∑ i : Fin 24, (35 + (if i ∈ T then 476 else 0)) :=
      Finset.sum_congr rfl fun i _ => decomp i
    _ = _ := by rw [Finset.sum_add_distrib, layer]; norm_num
  have hT : T.card = 6 := by omega
  have miss (i : Fin 24) (hi : i ∈ T) :
      (∑ s ∈ H, if i ∉ s then (1 : ℕ) else 0) = 17 := by
    have he := Finset.sum_congr (s₁ := H) rfl (fun s _ =>
      show (if i ∈ s then 1 else 0) + (if i ∉ s then 1 else 0) = (1 : ℕ) by
        by_cases h : i ∈ s <;> simp [h])
    rw [Finset.sum_add_distrib, bits H (fun s => i ∈ s)] at he
    have hv : d i = 511 := (Finset.mem_filter.mp hi).2
    change d i + _ = _ at he
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hm] at he
    omega
  let K := H.filter fun s => T ⊆ s
  have sub : K ⊆ Finset.univ.image (fun i : Fin 24 => insert i T) := by
    intro s hh
    obtain ⟨hsH,hTs⟩ := Finset.mem_filter.mp hh
    have h7 := hs s hsH
    have hn : ¬s ⊆ T := by
      intro h
      have := Finset.card_le_card h
      omega
    obtain ⟨i,hsi,hiT⟩ : ∃ i ∈ s, i ∉ T := by
      by_contra! h
      exact hn (fun i hi => h i hi)
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hsi
      · exact hTs hj
    · rw [Finset.card_insert_of_notMem hiT, hT, h7]
  have hK : K.card ≤ 24 := calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ (Finset.univ : Finset (Fin 24)).card := Finset.card_image_le
    _ = _ := by simp
  have countbad :
      (∑ s ∈ H, ∑ i ∈ T, if i ∉ s then (1 : ℕ) else 0) = 102 := calc
    _ = ∑ i ∈ T, ∑ s ∈ H, if i ∉ s then (1 : ℕ) else 0 := Finset.sum_comm
    _ = ∑ _i ∈ T, 17 := Finset.sum_congr rfl miss
    _ = _ := by simp [hT]
  have cover (s : Finset (Fin 24)) :
      1 ≤ (if T ⊆ s then 1 else 0) + ∑ i ∈ T, if i ∉ s then (1 : ℕ) else 0 := by
    by_cases h : T ⊆ s
    · simp [h]
    · obtain ⟨i,hi,his⟩ : ∃ i ∈ T, i ∉ s := by
        by_contra! ha
        exact h (fun j hj => ha j hj)
      simpa [h,his] using
        (Finset.single_le_sum (f := fun j => if j ∉ s then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hi)
  have hgood : (∑ s ∈ H, if T ⊆ s then (1 : ℕ) else 0) = K.card :=
    bits H (fun s => T ⊆ s)
  have hone : (∑ _s ∈ H, (1 : ℕ)) = H.card := by simp
  have he := Finset.sum_le_sum (s := H) (fun s _ => cover s)
  rw [Finset.sum_add_distrib, hgood, countbad, hone] at he
  omega

def hist {R : Type*} [Fintype R] (b : R → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun r => b r = j).card

/-- `x` is the set of minus coordinates. Row `r` pins precisely `s r`,
with minus pins `a r`. -/
def Realizes {R : Type*} (n : ℕ) (b : R → ℕ) : Prop :=
  ∃ s a : R → Finset (Fin n),
    (∀ r, (s r).card = 6 ∧ a r ⊆ s r ∧ (a r).card = b r) ∧
    ∀ x : Finset (Fin n), ∀ r t, x ∩ s r = a r → x ∩ s t = a t → r = t

private def layer (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

private theorem layer_mem {n k : ℕ} {x : Finset (Fin n)} :
    x ∈ layer n k ↔ x.card = k := by simp [layer, Finset.mem_powersetCard]

private theorem layer_card (n k : ℕ) : (layer n k).card = n.choose k := by simp [layer]

private theorem row_count {n : ℕ} (s a : Finset (Fin n)) (k : ℕ)
    (has : a ⊆ s) (hk : a.card ≤ k) :
    ((layer n k).filter fun x => x ∩ s = a).card =
      (n-s.card).choose (k-a.card) := by
  classical
  have sub (x : Finset (Fin n)) : x \ s ⊆ sᶜ :=
    fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
  have dis (t : Finset (Fin n)) (ht : t ⊆ sᶜ) : Disjoint a t :=
    Finset.disjoint_left.mpr fun i hi hit => (Finset.mem_compl.mp (ht hit)) (has hi)
  have recover (x : Finset (Fin n)) (hx : x ∩ s = a) : a ∪ (x \ s) = x := by
    rw [← hx]
    ext i
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    tauto
  calc
    _ = ((sᶜ).powersetCard (k-a.card)).card := by
      apply Finset.card_bij (fun x _ => x \ s)
      · intro x hx
        obtain ⟨hu,he⟩ := Finset.mem_filter.mp hx
        have hc := congrArg Finset.card (recover x he)
        rw [Finset.card_union_of_disjoint (dis _ (sub x)), layer_mem.mp hu] at hc
        exact Finset.mem_powersetCard.mpr ⟨sub x, by omega⟩
      · intro x hx y hy hxy
        exact (recover x (Finset.mem_filter.mp hx).2).symm.trans
          ((congrArg (fun t => a ∪ t) hxy).trans (recover y (Finset.mem_filter.mp hy).2))
      · intro t ht
        obtain ⟨hts,htk⟩ := Finset.mem_powersetCard.mp ht
        have ih (i : Fin n) : i ∈ t → i ∉ s := fun hi => Finset.mem_compl.mp (hts hi)
        refine ⟨a ∪ t, Finset.mem_filter.mpr ⟨layer_mem.mpr ?_, ?_⟩, ?_⟩
        · rw [Finset.card_union_of_disjoint (dis _ hts), htk]
          omega
        · ext i
          have h₁ := ih i
          have h₂ : i ∈ a → i ∈ s := fun hi => has hi
          simp only [Finset.mem_inter, Finset.mem_union]
          tauto
        · ext i
          have h₁ := ih i
          have h₂ : i ∈ a → i ∈ s := fun hi => has hi
          simp only [Finset.mem_sdiff, Finset.mem_union]
          tauto
    _ = _ := by simp [Finset.card_compl]

private def marked (n k : ℕ) (i : Fin n) := (layer n k).filter fun x => i ∈ x

private def weight {n : ℕ} (k : ℕ) (s a : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ a then (n-s.card).choose (k-a.card)
  else if i ∈ s then 0 else (n-(s.card+1)).choose (k-(a.card+1))

private theorem marked_count {n : ℕ} (s a : Finset (Fin n)) (k : ℕ) (i : Fin n)
    (has : a ⊆ s) (hk : a.card + 1 ≤ k) :
    ((marked n k i).filter fun x => x ∩ s = a).card = weight k s a i := by
  classical
  by_cases bad : i ∈ s ∧ i ∉ a
  · have hem : ((marked n k i).filter fun x => x ∩ s = a) = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨hm,he⟩ := Finset.mem_filter.mp hx
        have hi : i ∈ x := (Finset.mem_filter.mp hm).2
        have hh := Finset.mem_inter.mpr ⟨hi,bad.1⟩
        rw [he] at hh
        exact (bad.2 hh).elim
      · simp
    simp [hem,weight,bad.1,bad.2]
  · have pin (x : Finset (Fin n)) :
        (i ∈ x ∧ x ∩ s = a) ↔ x ∩ insert i s = insert i a := by
      constructor
      · rintro ⟨hx,he⟩
        ext j
        by_cases hj : j = i
        · subst j; simp [hx]
        · simpa only [Finset.mem_inter, Finset.mem_insert, hj, false_or] using
            (Finset.ext_iff.mp he j)
      · intro he
        have hi : i ∈ x ∩ insert i s := by rw [he]; simp
        have hx := (Finset.mem_inter.mp hi).1
        refine ⟨hx, ?_⟩
        ext j
        by_cases hj : j = i
        · subst j
          simp only [Finset.mem_inter, hx, true_and]
          exact ⟨fun h => by by_contra hn; exact bad ⟨h,hn⟩, fun h => has h⟩
        · simpa only [Finset.mem_inter, Finset.mem_insert, hj, false_or] using
            (Finset.ext_iff.mp he j)
    have heq : ((marked n k i).filter fun x => x ∩ s = a) =
        ((layer n k).filter fun x => x ∩ insert i s = insert i a) := by
      ext x
      simp only [marked, Finset.mem_filter, and_assoc, pin]
    have hsub : insert i a ⊆ insert i s := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (has hj)
    have hle : (insert i a).card ≤ k := by
      by_cases ha : i ∈ a
      · rw [Finset.insert_eq_of_mem ha]; omega
      · rwa [Finset.card_insert_of_notMem ha]
    rw [heq, row_count _ _ _ hsub hle]
    by_cases ha : i ∈ a
    · simp [weight,ha,has ha]
    · have hn : i ∉ s := fun h => bad ⟨h,ha⟩
      simp [weight,ha,hn]

private theorem marked_card {n k : ℕ} (i : Fin n) (hk : 1 ≤ k) :
    (marked n k i).card = (n-1).choose (k-1) := by
  simpa [weight] using marked_count (∅ : Finset (Fin n)) ∅ k i
    (Finset.Subset.rfl) (by simpa using hk)

private noncomputable def holes {n : ℕ} {R : Type*} (U : Finset (Finset (Fin n)))
    (s a : R → Finset (Fin n)) := by
  classical
  exact U.filter fun x => ∀ r, x ∩ s r ≠ a r

private theorem partition_rows {n : ℕ} {R : Type*} [Fintype R] (U : Finset (Finset (Fin n)))
    (s a : R → Finset (Fin n))
    (hd : ∀ x : Finset (Fin n), ∀ r t, x ∩ s r = a r → x ∩ s t = a t → r = t) :
    (holes U s a).card + (∑ r, (U.filter fun x => x ∩ s r = a r).card) = U.card := by
  classical
  have pt (x : Finset (Fin n)) :
      (if ∀ r, x ∩ s r ≠ a r then 1 else 0) +
        (∑ r, if x ∩ s r = a r then 1 else 0) = (1 : ℕ) := by
    by_cases h : ∃ r, x ∩ s r = a r
    · obtain ⟨j,hj⟩ := h
      have hn : ¬ ∀ r, x ∩ s r ≠ a r := fun hh => hh j hj
      rw [if_neg hn, zero_add, Finset.sum_eq_single j, if_pos hj]
      · intro r _ hr
        exact if_neg (fun e => hr (hd x r j e hj))
      · simp
    · have hn (r : R) : x ∩ s r ≠ a r := fun e => h ⟨r,e⟩
      simp [hn]
  have he := Finset.sum_congr (s₁ := U) rfl (fun x _ => pt x)
  rw [Finset.sum_add_distrib, Finset.sum_comm] at he
  have hone : (∑ _x ∈ U, (1 : ℕ)) = U.card := by simp
  rw [hone] at he
  simpa only [bits,holes] using he

private theorem grouped {R : Type*} [Fintype R] (b : R → ℕ) (hb : ∀ r, b r ≤ 2)
    (f : ℕ → ℕ) : (∑ r, f (b r)) =
      hist b 0 * f 0 + hist b 1 * f 1 + hist b 2 * f 2 := by
  have pt (r : R) : f (b r) = (if b r = 0 then f 0 else 0) +
      (if b r = 1 then f 1 else 0) + (if b r = 2 then f 2 else 0) := by
    have hh := hb r
    rcases (show b r = 0 ∨ b r = 1 ∨ b r = 2 by omega) with h | h | h <;> simp [h]
  simp_rw [pt]
  simp [Finset.sum_add_distrib, ← Finset.sum_filter, hist, nsmul_eq_mul]

private theorem residual {n : ℕ} {R : Type*} [Fintype R] (b : R → ℕ)
    (hb : ∀ r, b r ≤ 2) (s a : R → Finset (Fin n))
    (hw : ∀ r, (s r).card = 6 ∧ a r ⊆ s r ∧ (a r).card = b r)
    (hd : ∀ x : Finset (Fin n), ∀ r t, x ∩ s r = a r → x ∩ s t = a t → r = t)
    (k : ℕ) (hk : 2 ≤ k) :
    (holes (layer n k) s a).card +
      (hist b 0 * (n-6).choose k + hist b 1 * (n-6).choose (k-1) +
        hist b 2 * (n-6).choose (k-2)) = n.choose k := by
  have c (r : R) : ((layer n k).filter fun x => x ∩ s r = a r).card =
      (n-6).choose (k-b r) := by
    rw [row_count _ _ k (hw r).2.1 (by rw [(hw r).2.2]; exact (hb r).trans hk),
      (hw r).1, (hw r).2.2]
  have hh := partition_rows (layer n k) s a hd
  simp_rw [c] at hh
  have g := grouped b hb (fun j => (n-6).choose (k-j))
  simpa only [g, layer_card, Nat.sub_zero] using hh

private theorem marginal {n : ℕ} {R : Type*} [Fintype R] (b : R → ℕ)
    (hb : ∀ r, b r ≤ 2) (s a : R → Finset (Fin n))
    (hw : ∀ r, (s r).card = 6 ∧ a r ⊆ s r ∧ (a r).card = b r)
    (hd : ∀ x : Finset (Fin n), ∀ r t, x ∩ s r = a r → x ∩ s t = a t → r = t)
    (k : ℕ) (hk : 3 ≤ k) (i : Fin n) :
    ((holes (layer n k) s a).filter fun x => i ∈ x).card +
      (∑ r, weight k (s r) (a r) i) = (n-1).choose (k-1) := by
  classical
  have heq : holes (marked n k i) s a = (holes (layer n k) s a).filter (fun x => i ∈ x) := by
    ext x
    simp only [holes, marked, Finset.mem_filter]
    tauto
  have c (r : R) : ((marked n k i).filter fun x => x ∩ s r = a r).card =
      weight k (s r) (a r) i := marked_count _ _ _ _ (hw r).2.1
        (by rw [(hw r).2.2]; have := hb r; omega)
  have hh := partition_rows (marked n k i) s a hd
  simpa only [heq, c, marked_card i (by omega : 1 ≤ k)] using hh

private theorem no_zero {R : Type*} [Fintype R] (b : R → ℕ) (h : hist b 0 = 0) (r : R) :
    b r ≠ 0 := by
  have he : (Finset.univ.filter fun j => b j = 0) = ∅ := Finset.card_eq_zero.mp h
  simpa using Finset.ext_iff.mp he r

private theorem exclude25 {R : Type*} [Fintype R] (b : R → ℕ) (hb : ∀ r, b r ≤ 2)
    (h0 : hist b 0 = 0) (h1 : hist b 1 = 1) (h2 : hist b 2 = 38) :
    ¬ Realizes 25 b := by
  classical
  rintro ⟨s,a,hw,hd⟩
  have ht := residual b hb s a hw hd 8 (by decide)
  rw [h0,h1,h2] at ht
  norm_num [Nat.choose] at ht
  obtain ⟨r₀,hr⟩ := Finset.card_eq_one.mp
    (show (Finset.univ.filter fun r => b r = 1).card = 1 from h1)
  have one (r : R) : b r = 1 ↔ r = r₀ := by simpa using Finset.ext_iff.mp hr r
  obtain ⟨i,his,hia⟩ : ∃ i ∈ s r₀, i ∉ a r₀ := by
    by_contra! h
    have hh := Finset.card_le_card (show s r₀ ⊆ a r₀ from fun j hj => h j hj)
    rw [(hw r₀).1,(hw r₀).2.2,(one r₀).mpr rfl] at hh
    omega
  have hm := marginal b hb s a hw hd 8 (by decide) i
  have dv (r : R) : 1428 ∣ weight 8 (s r) (a r) i := by
    by_cases e : r = r₀
    · subst r; simp [weight,his,hia]
    · have hnot : b r ≠ 1 := fun hh => e ((one r).mp hh)
      have v : b r = 2 := by have := no_zero b h0 r; have := hb r; omega
      have vv := (hw r).2.2.trans v
      by_cases hn : i ∈ a r <;> by_cases hp : i ∈ s r <;>
        simp [weight,hn,hp,(hw r).1,vv] <;> decide
  obtain ⟨j,hj⟩ : 1428 ∣ (∑ r, weight 8 (s r) (a r) i) :=
    Finset.dvd_sum (fun r _ => dv r)
  rw [hj] at hm
  norm_num [Nat.choose] at hm
  have hle := Finset.card_le_card
    (Finset.filter_subset (fun x => i ∈ x) (holes (layer 25 8) s a))
  omega

private theorem exclude24 {R : Type*} [Fintype R] (b : R → ℕ) (hb : ∀ r, b r ≤ 2)
    (h0 : hist b 0 = 0) (h1 : hist b 1 = 2) (h2 : hist b 2 = 36) :
    ¬ Realizes 24 b := by
  classical
  rintro ⟨s,a,hw,hd⟩
  apply two_minus_profile (holes (layer 24 7) s a)
  · intro x hx
    exact layer_mem.mp (Finset.mem_filter.mp hx).1
  · have ht := residual b hb s a hw hd 7 (by decide)
    rw [h0,h1,h2] at ht
    norm_num [Nat.choose] at ht
    omega
  · intro i
    have hm := marginal b hb s a hw hd 7 (by decide) i
    have dv (r : R) : 476 ∣ weight 7 (s r) (a r) i := by
      have hh := hb r
      have hn := no_zero b h0 r
      rcases (show b r = 1 ∨ b r = 2 by omega) with h | h <;>
        have hc := (hw r).2.2.trans h <;>
        by_cases he : i ∈ a r <;> by_cases hp : i ∈ s r <;>
          simp [weight,he,hp,(hw r).1,hc] <;> decide
    obtain ⟨j,hj⟩ : 476 ∣ (∑ r, weight 7 (s r) (a r) i) :=
      Finset.dvd_sum (fun r _ => dv r)
    refine ⟨j,?_⟩
    rw [hj] at hm
    simpa only [show (24-1).choose (7-1) = 100947 by decide] using hm

/-- At the arity obtained by opposite-pin compression, neither surviving
histogram is realizable. No hypothesis about layer or marginal counts is needed. -/
theorem compressed_packing_obstruction {R : Type*} [Fintype R] (b : R → ℕ)
    (hb : ∀ r, b r ≤ 2) (hgain : 3*hist b 0 + 2*hist b 1 + hist b 2 = 40) :
    ¬ Realizes (if 5*hist b 1 + 8*hist b 2 < 300 then 24 else 25) b := by
  intro pack
  apply Or.elim (surviving_profiles _ _ _ hgain ?_ ?_)
  · rintro ⟨h0,h1,h2⟩
    exact exclude25 b hb h0 h1 h2 (by simpa [h1,h2] using pack)
  · rintro ⟨h0,h1,h2⟩
    exact exclude24 b hb h0 h1 h2 (by simpa [h1,h2] using pack)
  · intro h
    obtain ⟨s,a,hw,hd⟩ : Realizes 24 b := by simpa [h] using pack
    have ht := residual b hb s a hw hd 7 (by decide)
    norm_num [Nat.choose] at ht
    omega
  · intro h
    have hh : ¬5*hist b 1 + 8*hist b 2 < 300 := by omega
    obtain ⟨s,a,hw,hd⟩ : Realizes 25 b := by simpa [hh] using pack
    have ht := residual b hb s a hw hd 8 (by decide)
    norm_num [Nat.choose] at ht
    omega

end UnbalancedSix
```
