```lean
namespace EqualWidthTensor

open scoped Classical BigOperators

noncomputable section

def point {I : Type} (A : Finset I) : I → Bool :=
  fun i => decide (i ∈ A)

def Minimal {I : Type} (f : (I → Bool) → Bool) (B : Finset I) : Prop :=
  ∀ A ⊆ B, f (point A) = true ↔ A = B

def plug {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun z => f (fun i => g (fun j => z (i,j)))

private theorem plug_minimal {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {D : Finset J} (hg : g (fun _ => false) = false)
    (hb : Minimal f B) (hd : Minimal g D) :
    Minimal (plug f g) (B.product D) := by
  classical
  intro A hA
  let R (i : I) := Finset.univ.filter (fun j : J => (i,j) ∈ A)
  let T := B.filter (fun i => R i = D)
  have memR (i : I) (j : J) : j ∈ R i ↔ (i,j) ∈ A := by simp [R]
  have sub (i : I) : R i ⊆ D := by
    intro j hj
    exact (Finset.mem_product.mp (hA ((memR i j).mp hj))).2
  have decoded : (fun i => g (fun j => point A (i,j))) = point T := by
    funext i
    have row : (fun j => point A (i,j)) = point (R i) := by
      funext j
      simp [point, R]
    rw [row]
    by_cases hi : i ∈ B
    · by_cases e : R i = D
      · rw [(hd (R i) (sub i)).mpr e]
        simp [point, T, hi, e]
      · have off : g (point (R i)) = false := by
          cases h : g (point (R i)) with
          | false => rfl
          | true => exact (e ((hd _ (sub i)).mp h)).elim
        rw [off]
        simp [point, T, hi, e]
    · have emp : R i = ∅ := by
        by_contra ne
        obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr ne
        exact hi (Finset.mem_product.mp (hA ((memR i j).mp hj))).1
      have zero : point (∅ : Finset J) = (fun _ => false) := by
        funext j
        simp [point]
      rw [emp, zero, hg]
      simp [point, T, hi]
  change f (fun i => g (fun j => point A (i,j))) = true ↔ _
  rw [decoded, hb T (Finset.filter_subset _ _)]
  constructor
  · intro he
    apply Finset.Subset.antisymm hA
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have ht : i ∈ T := he.symm ▸ hi
    have er : R i = D := (Finset.mem_filter.mp ht).2
    exact (memR i j).mp (er.symm ▸ hj)
  · intro he
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨hi, ?_⟩
    ext j
    rw [memR, he]
    simp [hi]

private theorem bool_toggle {a b : Bool} : a ≠ b → a = !b := by
  cases a <;> cases b <;> decide

private theorem plug_sensitivity {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (plug f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro z _
  let r (i : I) (j : J) := z (i,j)
  let y (i : I) := g (r i)
  let U := Finset.univ.filter (fun i => f (flip y {i}) ≠ f y)
  let V (i : I) := Finset.univ.filter (fun j => g (flip (r i) {j}) ≠ g (r i))
  let spread (i : I) := (V i).image (fun j => (i,j))
  have sub : (Finset.univ.filter (fun p : I × J =>
      plug f g (flip z {p}) ≠ plug f g z)) ⊆ U.biUnion spread := by
    rintro ⟨i,j⟩ hij
    let y' (a : I) := g (fun b => flip z {(i,j)} (a,b))
    have hc : f y' ≠ f y := (Finset.mem_filter.mp hij).2
    have same (a : I) (ha : a ≠ i) : y' a = y a := by
      apply congrArg g
      funext b
      simp [flip, r, ha]
    have diag : y' i = g (flip (r i) {j}) := by
      apply congrArg g
      funext b
      simp [flip, r]
    have cross : y' i ≠ y i := by
      intro e
      apply hc
      apply congrArg f
      funext a
      by_cases ha : a = i
      · simpa only [ha] using e
      · exact same a ha
    have outer : y' = flip y {i} := by
      funext a
      by_cases ha : a = i
      · subst a
        simpa [flip] using bool_toggle cross
      · simpa [flip, ha] using same a ha
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa only [outer] using hc
    · apply Finset.mem_image.mpr
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [diag] using cross
  calc
    sensitivityAt (plug f g) z ≤ (U.biUnion spread).card := Finset.card_le_card sub
    _ ≤ ∑ i ∈ U, (spread i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ U, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      calc
        (spread i).card ≤ (V i).card := by apply Finset.card_image_le
        _ ≤ sensitivity g :=
          Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ (r i))
    _ = U.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g :=
      Nat.mul_le_mul_right _ (show U.card ≤ sensitivity f from
        Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y))

def Ax (I : Type) : ℕ → Type
  | 0 => Unit
  | k+1 => I × Ax I k

instance axFintype (I : Type) [Fintype I] (k : ℕ) : Fintype (Ax I k) := by
  induction k with
  | zero => exact (inferInstance : Fintype Unit)
  | succ k ih =>
    letI : Fintype (Ax I k) := ih
    exact (inferInstance : Fintype (I × Ax I k))

def power {I : Type} (f : (I → Bool) → Bool) :
    (k : ℕ) → (Ax I k → Bool) → Bool
  | 0 => fun z => z ()
  | k+1 => plug f (power f k)

def box {I K : Type} (B : K → Finset I) :
    (k : ℕ) → (Fin k → K) → Finset (Ax I k)
  | 0, _ => {()}
  | k+1, w => (B (w 0)).product (box B k (fun t => w t.succ))

private theorem unit_minimal :
    Minimal (fun z : Unit → Bool => z ()) ({()} : Finset Unit) := by
  intro A hA
  simp only [point, decide_eq_true_eq]
  constructor
  · intro h
    exact Finset.Subset.antisymm hA (Finset.singleton_subset_iff.mpr h)
  · rintro rfl
    exact Finset.mem_singleton_self _

private theorem all_words {I K : Type} [Fintype I]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) (k : ℕ) :
    power f k (fun _ => false) = false ∧
    sensitivity (power f k) ≤ sensitivity f ^ k ∧
    (∀ w, Minimal (power f k) (box B k w) ∧
      (box B k w).card = ∏ t : Fin k, (B (w t)).card) ∧
    Pairwise (fun u v => Disjoint (box B k u) (box B k v)) := by
  classical
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [pow_zero]
      apply Finset.sup_le
      intro x _
      calc
        sensitivityAt (power f 0) x ≤ (Finset.univ : Finset (Ax I 0)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by change (Finset.univ : Finset Unit).card = 1; simp
    · intro w
      refine ⟨unit_minimal, ?_⟩
      change ({()} : Finset Unit).card = ∏ t : Fin 0, (B (w t)).card
      simp
    · intro u v huv
      exact (huv (Subsingleton.elim u v)).elim
  | succ k ih =>
    obtain ⟨h0,hS,hB,hD⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · change f (fun _ : I => power f k (fun _ => false)) = false
      simpa only [h0] using hf
    · calc
        sensitivity (power f (k+1)) ≤ sensitivity f * sensitivity (power f k) :=
          plug_sensitivity f (power f k)
        _ ≤ sensitivity f * sensitivity f ^ k := Nat.mul_le_mul_left _ hS
        _ = _ := by rw [pow_succ, Nat.mul_comm]
    · intro w
      let tail : Fin k → K := fun t => w t.succ
      refine ⟨plug_minimal h0 (hb (w 0)) (hB tail).1, ?_⟩
      change (B (w 0) ×ˢ box B k tail).card = ∏ t : Fin (k+1), (B (w t)).card
      rw [Finset.card_product, (hB tail).2, Fin.prod_univ_succ]
    · intro u v huv
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hu hv
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hu
      obtain ⟨hi',hj'⟩ := Finset.mem_product.mp hv
      have e : u 0 = v 0 := by
        by_contra ne
        exact Finset.disjoint_left.mp (hd ne) hi hi'
      have et : (fun t : Fin k => u t.succ) = (fun t : Fin k => v t.succ) := by
        by_contra ne
        exact Finset.disjoint_left.mp (hD ne) hj hj'
      exact huv (funext fun t => Fin.cases e (fun j => congrFun et j) t)

theorem equal_width_layer {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) (k : ℕ) :
    ∃ (W : Finset (Fin k → K)) (d : ℕ),
      power f k (fun _ => false) = false ∧
      sensitivity (power f k) ≤ sensitivity f ^ k ∧
      Fintype.card K ^ k ≤ (k+1) ^ Fintype.card K * W.card ∧
      (∀ w ∈ W, Minimal (power f k) (box B k w) ∧ (box B k w).card = d) ∧
      Pairwise (fun u v => Disjoint (box B k u) (box B k v)) := by
  classical
  obtain ⟨h0,hs,hb',hd'⟩ := all_words f hf B hb hd k
  let hist (w : Fin k → K) (a : K) : Fin (k+1) :=
    ⟨(Finset.univ.filter (fun t => w t = a)).card, Nat.lt_succ_of_le (by
      simpa using Finset.card_le_card
        (Finset.filter_subset (fun t : Fin k => w t = a) Finset.univ))⟩
  let fiber (c : K → Fin (k+1)) :=
    Finset.univ.filter (fun w : Fin k → K => hist w = c)
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (K → Fin (k+1))) (fun b => (fiber b).card)
    Finset.univ_nonempty
  refine ⟨fiber c, ∏ a : K, (B a).card ^ (c a).val, h0, hs, ?_, ?_, hd'⟩
  · have cover : (Finset.univ : Finset (Fin k → K)) ⊆ Finset.univ.biUnion fiber := by
      intro w _
      exact Finset.mem_biUnion.mpr ⟨hist w, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    calc
      Fintype.card K ^ k = (Finset.univ : Finset (Fin k → K)).card := by simp
      _ ≤ (Finset.univ.biUnion fiber).card := Finset.card_le_card cover
      _ ≤ ∑ b : K → Fin (k+1), (fiber b).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _b : K → Fin (k+1), (fiber c).card :=
        Finset.sum_le_sum fun b h => hmax b h
      _ = _ := by simp
  · intro w hw
    have ew : hist w = c := (Finset.mem_filter.mp hw).2
    refine ⟨(hb' w).1, ?_⟩
    rw [(hb' w).2, ← ew]
    calc
      (∏ t : Fin k, (B (w t)).card) =
          ∏ t : Fin k, ∏ a : K, (if w t = a then (B a).card else 1) := by simp
      _ = ∏ a : K, ∏ t : Fin k, (if w t = a then (B a).card else 1) :=
        Finset.prod_comm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro a _
        simp [hist, ← Finset.prod_filter]

private theorem remove_polynomial {m r C d : ℕ}
    (h : ∀ k : ℕ, m^k ≤ C * (k+1)^d * r^k) : m ≤ r := by
  by_contra! hmr
  by_cases hr : r = 0
  · have hz : m = 0 := by simpa [hr] using h 1
    omega
  have bern (l : ℕ) : (r+l)*r^l ≤ r*m^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      calc
        (r+(l+1))*r^(l+1) ≤ ((r+l)*r^l)*(r+1) := by
          rw [pow_succ]
          nlinarith only [Nat.zero_le (l*r^l)]
        _ ≤ (r*m^l)*m := Nat.mul_le_mul ih (by omega)
        _ = r*m^(l+1) := by rw [pow_succ, Nat.mul_assoc]
  let t := C*r^(d+1)*(d+2)^d+1
  have ht : 0 < t := by dsimp [t]; omega
  have hscale : t*(d+1)+1 ≤ t*(d+2) := by nlinarith only [ht]
  have low : (t*r^t)^(d+1) ≤ (r*m^t)^(d+1) := by
    apply Nat.pow_le_pow_left
    exact (Nat.mul_le_mul_right _ (show t ≤ r+t by omega)).trans (bern t)
  have aux : t^(d+1)*r^(t*(d+1)) ≤
      (C*r^(d+1)*(t*(d+2))^d)*r^(t*(d+1)) := by
    calc
      _ = (t*r^t)^(d+1) := by rw [mul_pow, ← pow_mul]
      _ ≤ (r*m^t)^(d+1) := low
      _ = r^(d+1)*m^(t*(d+1)) := by rw [mul_pow, pow_mul]
      _ ≤ r^(d+1)*(C*(t*(d+1)+1)^d*r^(t*(d+1))) :=
        Nat.mul_le_mul_left _ (h _)
      _ ≤ r^(d+1)*(C*(t*(d+2))^d*r^(t*(d+1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hscale _)))
      _ = _ := by ac_rfl
  have cancel {a b c : ℕ} (hh : a*c ≤ b*c) (hc : 0 < c) : a ≤ b := by
    by_contra! h'
    exact (not_lt_of_ge hh) (Nat.mul_lt_mul_of_pos_right h' hc)
  have cut := cancel aux (pow_pos (Nat.pos_of_ne_zero hr) _)
  have cut' : t*t^d ≤ (C*r^(d+1)*(d+2)^d)*t^d := by
    calc
      _ = t^(d+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ _ := cut
      _ = _ := by rw [mul_pow]; ac_rfl
  have bad := cancel cut' (pow_pos ht d)
  dsimp only [t] at bad
  omega

def LayerBound (C : ℕ) : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (B : K → Finset I) (d : ℕ),
    f (fun _ => false) = false →
    (∀ j, Minimal f (B j) ∧ (B j).card = d) →
    (Pairwise fun a b => Disjoint (B a) (B b)) →
    Fintype.card K ≤ C * sensitivity f ^ 2

private theorem normalized_square {C : ℕ} (H : LayerBound C)
    {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (hf : f (fun _ => false) = false)
    (B : K → Finset I) (hb : ∀ a, Minimal f (B a))
    (hd : Pairwise fun a b => Disjoint (B a) (B b)) :
    Fintype.card K ≤ sensitivity f ^ 2 := by
  classical
  apply remove_polynomial (C := C) (d := Fintype.card K)
  intro k
  obtain ⟨W,d,h0,hs,hcount,hW,hD⟩ := equal_width_layer f hf B hb hd k
  have hu : W.card ≤ C * sensitivity (power f k) ^ 2 := by
    simpa using H (Ax I k) ↥W (power f k) (fun w => box B k w.val) d h0
      (fun w => hW w.val w.property)
      (fun {a b} ne => hD (fun e => ne (Subtype.ext e)))
  have sw : (sensitivity f ^ k)^2 = (sensitivity f ^ 2)^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ ≤ (k+1)^Fintype.card K * W.card := hcount
    _ ≤ (k+1)^Fintype.card K * (C * sensitivity (power f k)^2) :=
      Nat.mul_le_mul_left _ hu
    _ ≤ (k+1)^Fintype.card K * (C * (sensitivity f ^ k)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _))
    _ = _ := by rw [sw]; ac_rfl

private def translate {I : Type} (x z : I → Bool) : I → Bool :=
  fun i => if z i then !(x i) else x i

private def rooted {I : Type} (f : (I → Bool) → Bool) (x : I → Bool) :
    (I → Bool) → Bool :=
  fun z => decide (f (translate x z) ≠ f x)

private theorem rooted_block {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) : rooted f x (point B) = true ↔ f (flip x B) ≠ f x := by
  classical
  have e : translate x (point B) = flip x B := by
    funext i
    by_cases h : i ∈ B <;> simp [translate, point, flip, h]
  simp [rooted, e]

private theorem rooted_sens {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : sensitivity (rooted f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  refine le_trans (b := sensitivityAt f (translate x z)) ?_
    (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _))
  apply Finset.card_le_card
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro he
  apply (Finset.mem_filter.mp hi).2
  have e : translate x (flip z {i}) = flip (translate x z) {i} := by
    funext j
    by_cases hj : j = i
    · subst j
      cases hz : z i <;> simp [translate, flip, hz]
    · simp [translate, flip, hj]
  simp only [rooted, e, he]

private theorem contains_minimal {I : Type} (f : (I → Bool) → Bool)
    (B : Finset I) (hb : f (point B) = true) : ∃ A ⊆ B, Minimal f A := by
  classical
  let S := B.powerset.filter (fun A => f (point A) = true)
  have mem {A : Finset I} : A ∈ S ↔ A ⊆ B ∧ f (point A) = true := by simp [S]
  obtain ⟨A,hA,hm⟩ := Finset.exists_min_image S Finset.card
    ⟨B, mem.mpr ⟨Finset.Subset.rfl, hb⟩⟩
  obtain ⟨hAB,ha⟩ := mem.mp hA
  refine ⟨A,hAB,?_⟩
  intro D hDA
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le hDA (hm D (mem.mpr ⟨hDA.trans hAB,h⟩))
  · rintro rfl
    exact ha

theorem P_of_layerBound {C : ℕ} (H : LayerBound C) : P := by
  classical
  refine ⟨1, fun n f => ?_⟩
  have hs : blockSensitivity f ≤ sensitivity f ^ 2 := by
    unfold blockSensitivity
    apply Finset.sup_le
    intro x _
    unfold blockSensitivityAt
    apply Finset.sup_le
    intro blocks _
    split_ifs with h
    · have hchoose (j : ↥blocks) : ∃ A ⊆ j.val, Minimal (rooted f x) A :=
        contains_minimal _ _ ((rooted_block f x j.val).mpr (h.2 _ j.property).2)
      choose B hsub hmin using hchoose
      have dis : Pairwise fun i j => Disjoint (B i) (B j) := by
        intro i j hij
        exact (h.1 _ i.property _ j.property (fun e => hij (Subtype.ext e))).mono
          (hsub i) (hsub j)
      have ex : translate x (fun _ => false) = x := by
        funext i
        simp [translate]
      have hz : rooted f x (fun _ => false) = false := by simp [rooted, ex]
      have hh : blocks.card ≤ sensitivity (rooted f x) ^ 2 := by
        simpa using normalized_square H (rooted f x) hz B hmin dis
      exact hh.trans (Nat.pow_le_pow_left (rooted_sens f x) _)
    · exact Nat.zero_le _
  rw [one_mul]
  exact_mod_cast hs

def LogLayerBound (C a : ℕ) : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (B : K → Finset I) (d l : ℕ),
    Fintype.card I ≤ 2^l →
    f (fun _ => false) = false →
    (∀ j, Minimal f (B j) ∧ (B j).card = d) →
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    Fintype.card K ≤ C * (l+1)^a * sensitivity f ^ 2

private theorem ax_card (I : Type) [Fintype I] (k : ℕ) :
    Fintype.card (Ax I k) = Fintype.card I ^ k := by
  induction k with
  | zero =>
    change Fintype.card Unit = Fintype.card I ^ 0
    simp
  | succ k ih =>
    change Fintype.card (I × Ax I k) = Fintype.card I ^ (k+1)
    rw [Fintype.card_prod, ih, pow_succ, Nat.mul_comm]

theorem P_of_logLayerBound {C a : ℕ} (H : LogLayerBound C a) : P := by
  classical
  apply P_of_layerBound (C := 1)
  intro I K _ _ f B d hf hb hd
  rw [one_mul]
  let n := Fintype.card I
  have expbound (v : ℕ) : v ≤ 2^v := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [pow_succ]
      have pos : 0 < (2:ℕ)^v := by positivity
      omega
  apply remove_polynomial (C := C*(n+1)^a) (d := a)
  intro k
  obtain ⟨hz,hs,hboxes,hdis⟩ := all_words f hf B (fun j => (hb j).1) hd k
  have hn : Fintype.card (Ax I k) ≤ 2^(n*k) := by
    rw [ax_card, pow_mul]
    exact Nat.pow_le_pow_left (expbound n) k
  have samewidth (w : Fin k → K) : (box B k w).card = d^k := by
    rw [(hboxes w).2]
    simp only [fun j => (hb j).2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hu := H (Ax I k) (Fin k → K) (power f k) (box B k) (d^k) (n*k) hn hz
    (fun w => ⟨(hboxes w).1, samewidth w⟩) hdis
  have hc : Fintype.card K ^ k ≤ C*(n*k+1)^a * sensitivity (power f k)^2 := by
    simpa using hu
  have scal : n*k+1 ≤ (n+1)*(k+1) := by nlinarith only [Nat.zero_le n, Nat.zero_le k]
  have swap : (sensitivity f ^ k)^2 = (sensitivity f ^ 2)^k := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ ≤ C*(n*k+1)^a * sensitivity (power f k)^2 := hc
    _ ≤ (C*((n+1)*(k+1))^a) * (sensitivity f^k)^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scal _))
        (Nat.pow_le_pow_left hs _)
    _ = _ := by
      rw [mul_pow, swap]
      exact congrArg (fun q : ℕ => q * (sensitivity f ^ 2)^k)
        (Nat.mul_assoc C ((n+1)^a) ((k+1)^a)).symm

private def push {J I : Type} (e : J ↪ I) (z : J → Bool) (i : I) : Bool :=
  decide (∃ j, e j = i ∧ z j = true)

private theorem push_at {J I : Type} (e : J ↪ I) (z : J → Bool) (q : J) :
    push e z (e q) = z q := by
  classical
  cases h : z q <;> simp [push, e.injective.eq_iff, h]

private theorem push_flip {J I : Type} (e : J ↪ I) (z : J → Bool) (q : J) :
    push e (flip z {q}) = flip (push e z) {e q} := by
  classical
  funext i
  by_cases hm : ∃ j, e j = i
  · obtain ⟨j,rfl⟩ := hm
    simp [flip, push_at, e.injective.eq_iff]
  · have hne : i ≠ e q := fun h => hm ⟨q,h.symm⟩
    have off (w : J → Bool) : push e w i = false := by
      have hn : ¬ ∃ j, e j = i ∧ w j = true :=
        fun ⟨j,hj,_⟩ => hm ⟨j,hj⟩
      simp [push, hn]
    simp [flip, hne, off]

private theorem push_point {J I : Type} (e : J ↪ I) (A : Finset J) :
    push e (point A) = point (A.map e) := by
  classical
  funext i
  have iffmem : (∃ j, e j = i ∧ point A j = true) ↔ i ∈ A.map e := by
    constructor
    · rintro ⟨j,hj,hA⟩
      exact Finset.mem_map.mpr ⟨j, by simpa [point] using hA, hj⟩
    · intro h
      obtain ⟨j,hA,hj⟩ := Finset.mem_map.mp h
      exact ⟨j,hj,by simp [point,hA]⟩
  change decide (∃ j, e j = i ∧ point A j = true) = decide (i ∈ A.map e)
  by_cases hi : i ∈ A.map e
  · simp [hi, iffmem.mpr hi]
  · simp [hi, mt iffmem.mp hi]

private theorem restrict_sens {J I : Type} [Fintype J] [Fintype I]
    (e : J ↪ I) (f : (I → Bool) → Bool) :
    sensitivity (fun z => f (push e z)) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro z _
  let U := Finset.univ.filter (fun j => f (push e (flip z {j})) ≠ f (push e z))
  have sub : U.map e ⊆ Finset.univ.filter
      (fun i => f (flip (push e z) {i}) ≠ f (push e z)) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have hx : f (push e (flip z {j})) ≠ f (push e z) := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [push_flip] at hx⟩
  calc
    sensitivityAt (fun w => f (push e w)) z ≤ sensitivityAt f (push e z) := by
      simpa only [Finset.card_map] using Finset.card_le_card sub
    _ ≤ sensitivity f := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

def row {K : Type} [Fintype K] (d : ℕ) (j : K) : Finset (K × Fin d) :=
  Finset.univ.filter (fun p => p.1 = j)

def RectangleBound (C a : ℕ) : Prop :=
  ∀ (K : Type) [Fintype K] (d l : ℕ) (g : (K × Fin d → Bool) → Bool),
    Fintype.card K * d ≤ 2^l →
    g (fun _ => false) = false →
    (∀ j, Minimal g (row d j)) →
    Fintype.card K ≤ C * (l+1)^a * sensitivity g ^ 2

/-- It suffices to bound the number of rows of an exact rectangle, with no
padding or unused coordinates. A polynomial loss in its log area is allowed. -/
theorem P_of_rectangleBound {C a : ℕ} (H : RectangleBound C a) : P := by
  classical
  apply P_of_logLayerBound (C := C) (a := a)
  intro I K _ _ f B d l hl hf hb hd
  let E (j : K) : Fin d ≃ ↥(B j) :=
    (finCongr (show d = Fintype.card ↥(B j) by simpa using (hb j).2.symm)).trans
      (Fintype.equivFin ↥(B j)).symm
  let e : (K × Fin d) ↪ I := {
    toFun := fun p => (E p.1 p.2).val
    inj' := by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      change (E i u).val = (E j v).val at h
      have eq : i = j := by
        by_contra hn
        exact Finset.disjoint_left.mp (hd hn) (E i u).property (h.symm ▸ (E j v).property)
      subst j
      have huv := (E i).injective (Subtype.ext h)
      cases huv
      rfl
  }
  have mrow (j : K) : (row d j).map e = B j := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨b,t⟩,hp,rfl⟩ := Finset.mem_map.mp hx
      have he : b = j := (Finset.mem_filter.mp hp).2
      subst b
      exact (E j t).property
    · intro hx
      let v : ↥(B j) := ⟨x,hx⟩
      refine Finset.mem_map.mpr ⟨(j,(E j).symm v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩, ?_⟩
      change ((E j) ((E j).symm v)).val = x
      simp [v]
  have hmin (j : K) : Minimal (fun z => f (push e z)) (row d j) := by
    intro A hA
    change f (push e (point A)) = true ↔ A = row d j
    have hAB : A.map e ⊆ B j := by
      rw [← mrow j]
      intro x hx
      obtain ⟨p,hp,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨p,hA hp,rfl⟩
    rw [push_point, (hb j).1 _ hAB, ← mrow j]
    constructor
    · intro eq
      apply Finset.Subset.antisymm hA
      intro p hp
      have hmem : e p ∈ (row d j).map e := Finset.mem_map.mpr ⟨p,hp,rfl⟩
      rw [← eq] at hmem
      obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hmem
      exact e.injective he ▸ hq
    · rintro rfl
      rfl
  have size : Fintype.card K * d ≤ Fintype.card I := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective e e.injective
  have zero : push e (fun _ => false) = (fun _ => false) := by
    funext i
    simp [push]
  have hz : f (push e (fun _ => false)) = false := by rwa [zero]
  exact (H K d l (fun z => f (push e z)) (size.trans hl) hz hmin).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (restrict_sens e f) _))

end

end EqualWidthTensor
```
