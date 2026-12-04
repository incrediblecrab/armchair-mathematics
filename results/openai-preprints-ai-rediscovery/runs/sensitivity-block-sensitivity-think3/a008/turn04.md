```lean
namespace PivotPeel

open scoped Classical BigOperators

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def edge (f : (I → Bool) → Bool) (x : I → Bool) (i : I) : Bool :=
  decide (f (flip x {i}) ≠ f x)

noncomputable def star (f : (I → Bool) → Bool) (x : I → Bool) (F : Finset I) :
    Finset I :=
  F.filter fun i => edge f x i = true

noncomputable def contained (B : J → Finset I) (F : Finset I) : Finset J :=
  Finset.univ.filter fun j => B j ⊆ F

/-- All first differences are constant on the indicated coordinate face. -/
def AffineOn (g : (I → Bool) → Bool) (x : I → Bool) (H : Finset I) : Prop :=
  ∀ A ⊆ H, ∀ i ∈ H,
    (g (flip (flip x A) {i}) = g (flip x A)) ↔ (g (flip x {i}) = g x)

private theorem emp (x : I → Bool) : flip x (∅ : Finset I) = x := by
  funext k
  simp [flip]

private theorem undo (x : I → Bool) (A : Finset I) : flip (flip x A) A = x := by
  classical
  funext k
  by_cases h : k ∈ A <;> simp [flip, h]

private theorem swap (x : I → Bool) (A B : Finset I) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext k
  by_cases h : k ∈ A <;> by_cases q : k ∈ B <;> simp [flip, h, q]

private theorem add_bit (x : I → Bool) {A : Finset I} {p : I} (hp : p ∉ A) :
    flip x (insert p A) = flip (flip x A) {p} := by
  classical
  funext i
  by_cases e : i = p
  · subst i
    simp [flip, hp]
  · simp [flip, e]

private theorem back (f : (I → Bool) → Bool) (x : I → Bool) (p : I) :
    edge f (flip x {p}) p = edge f x p := by
  unfold edge
  rw [undo]
  by_cases h : f x = f (flip x {p})
  · simp [h]
  · simp [h, Ne.symm h]

private theorem square (f : (I → Bool) → Bool) (x : I → Bool) (p i : I) :
    (edge f (flip x {i}) p = edge f x p) ↔
    (edge f (flip x {p}) i = edge f x i) := by
  unfold edge
  rw [swap x ({i} : Finset I) {p}]
  cases f x <;> cases f (flip x {i}) <;> cases f (flip x {p}) <;>
    cases f (flip (flip x {p}) {i}) <;> decide

private theorem insSub {E F : Finset I} {p : I} (hp : p ∈ F) (h : E ⊆ F) :
    insert p E ⊆ F := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hp
  · exact h hi

private theorem addOne (w : I → ℕ) {E F : Finset I} {p : I}
    (sub : E ⊆ F) (hp : p ∈ F) (out : p ∉ E) :
    w p + (∑ i ∈ E, w i) ≤ ∑ i ∈ F, w i := by
  classical
  simpa [out] using
    (Finset.sum_le_sum_of_subset_of_nonneg (f := w) (insSub hp sub)
      (fun _ _ _ => Nat.zero_le _))

private theorem addTwo (w : I → ℕ) {E F : Finset I} {p i : I}
    (sub : E ⊆ F) (hp : p ∈ F) (hi : i ∈ F) (hne : p ≠ i)
    (outp : p ∉ E) (outi : i ∉ E) :
    w p + (w i + ∑ k ∈ E, w k) ≤ ∑ k ∈ F, w k := by
  classical
  simpa [outi] using addOne w (insSub hi sub) hp
    (show p ∉ insert i E by simp [hne, outp])

private theorem discard (B : J → Finset I) (w : I → ℕ)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i ^ 2)
    (F R K : Finset I) (cover : ∀ i ∈ F, i ∉ R → i ∈ K) :
    (contained B F).card ≤ (contained B R).card + ∑ i ∈ K, w i ^ 2 := by
  classical
  let N := fun i : I => Finset.univ.filter fun j : J => i ∈ B j
  have sub : contained B F ⊆ contained B R ∪ K.biUnion N := by
    intro j hj
    have jf : B j ⊆ F := (Finset.mem_filter.mp hj).2
    apply Finset.mem_union.mpr
    by_cases jr : B j ⊆ R
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, jr⟩)
    · right
      by_contra hn
      apply jr
      intro i hij
      by_contra hout
      exact hn (Finset.mem_biUnion.mpr ⟨i, cover i (jf hij) hout,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩)
  have hc : (K.biUnion N).card ≤ ∑ i ∈ K, (N i).card := by
    apply Finset.card_biUnion_le
  exact (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      (hc.trans (Finset.sum_le_sum fun i _ => load i)) _))

private theorem allocation (r t d : ℕ) :
    r ^ 2 + r * (t+d) + d * (t+d) + t ^ 2 ≤ (r+(t+d)) ^ 2 := by
  nlinarith only [Nat.zero_le (r*(t+d)), Nat.zero_le (t*d)]

/-- A violating coordinate-price packing descends to a proper root face if a
maximal-price sensitive pivot has affine derivative on the root-insensitive
coordinates. The blocks kept on the smaller face are unchanged, so any
sensitivity pins on them are preserved. No degree assumption is needed. -/
set_option maxHeartbeats 1600000 in
theorem peel_affine_pivot
    (f : (I → Bool) → Bool) (x : I → Bool) (B : J → Finset I)
    (F : Finset I) (w : I → ℕ) (s : ℕ) (p : I)
    (load : ∀ i, (Finset.univ.filter fun j : J => i ∈ B j).card ≤ w i ^ 2)
    (budget : ∀ A ⊆ F, (∑ i ∈ star f (flip x A) F, w i) ≤ s)
    (excess : s ^ 2 < (contained B F).card)
    (hp : p ∈ star f x F)
    (largest : ∀ i ∈ star f x F, w i ≤ w p)
    (aff : AffineOn (fun z => edge f z p) x (F \ star f x F)) :
    ∃ R ⊆ F, p ∉ R ∧ ∃ t : ℕ,
      (∀ A ⊆ R, (∑ i ∈ star f (flip x A) R, w i) ≤ t) ∧
      t ^ 2 < (contained B R).card := by
  classical
  let H := F \ star f x F
  let T := H.filter fun i => edge f (flip x {p}) i = true
  let R := H \ T
  let C := (star f x F).erase p
  have hpF : p ∈ F := (Finset.mem_filter.mp hp).1
  have ep : edge f x p = true := (Finset.mem_filter.mp hp).2
  have hRH : R ⊆ H := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have hHF : H ⊆ F := fun _ hi => (Finset.mem_sdiff.mp hi).1
  have hRF : R ⊆ F := hRH.trans hHF
  have pH : p ∉ H := fun h => (Finset.mem_sdiff.mp h).2 hp
  have pR : p ∉ R := fun h => pH (hRH h)
  have pT : p ∉ T := fun h => pH (Finset.mem_filter.mp h).1
  have pC : p ∉ C := by simp [C]
  have dark (i : I) (hi : i ∈ H) : edge f x i = false := by
    cases e : edge f x i with
    | false => rfl
    | true => exact ((Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨hHF hi, e⟩)).elim
  have stable (i : I) (hi : i ∈ R) : edge f (flip x {p}) i = edge f x i := by
    rw [dark i (hRH hi)]
    cases e : edge f (flip x {p}) i with
    | false => rfl
    | true => exact ((Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨hRH hi, e⟩)).elim
  have flat (A : Finset I) (hA : A ⊆ R) (i : I) (hi : i ∈ R) :
      edge f (flip (flip x A) {i}) p = edge f (flip x A) p :=
    (aff A (hA.trans hRH) i (hRH hi)).2 ((square f x p i).2 (stable i hi))
  have stay : ∀ A : Finset I, A ⊆ R → edge f (flip x A) p = true := by
    intro A
    induction A using Finset.induction_on with
    | empty => intro _; simpa only [emp] using ep
    | @insert i A hi ih =>
      intro h
      have hA : A ⊆ R := fun k hk => h (Finset.mem_insert.mpr (.inr hk))
      rw [add_bit x hi, flat A hA i (h (Finset.mem_insert_self i A))]
      exact ih hA
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image R.powerset
    (fun D => ∑ i ∈ star f (flip x D) R, w i)
    (show R.powerset.Nonempty from ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩)
  have hAR := Finset.mem_powerset.mp ha
  let y := flip x A
  let W := star f y R
  let t := ∑ i ∈ W, w i
  have small : ∀ D ⊆ R, (∑ i ∈ star f (flip x D) R, w i) ≤ t :=
    fun D hD => hmax D (Finset.mem_powerset.mpr hD)
  have by₀ : (∑ i ∈ star f y F, w i) ≤ s := budget A (hAR.trans hRF)
  have by₁ : (∑ i ∈ star f (flip y {p}) F, w i) ≤ s := by
    have eq : flip x (insert p A) = flip y {p} := add_bit x (fun h => pR (hAR h))
    rw [← eq]
    exact budget _ (insSub hpF (hAR.trans hRF))
  have w₀ : W ⊆ star f y F := by
    intro i hi
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hRF hr, he⟩
  have w₁ : W ⊆ star f (flip y {p}) F := by
    intro i hi
    obtain ⟨hr, he⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hRF hr, ((square f y p i).1 (flat A hAR i hr)).trans he⟩
  have py₀ : p ∈ star f y F := Finset.mem_filter.mpr ⟨hpF, stay A hAR⟩
  have py₁ : p ∈ star f (flip y {p}) F :=
    Finset.mem_filter.mpr ⟨hpF, (back f y p).trans (stay A hAR)⟩
  have pW : p ∉ W := fun h => pR (Finset.mem_filter.mp h).1
  have rt : w p + t ≤ s := (addOne w w₀ py₀ pW).trans by₀
  have priceT (i : I) (hi : i ∈ T) : w i ≤ s - w p - t := by
    obtain ⟨ih, ei⟩ := Finset.mem_filter.mp hi
    have ne : p ≠ i := fun e => pT (e ▸ hi)
    have iw : i ∉ W := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hi
    have cross : edge f (flip y {p}) i ≠ edge f y i := by
      intro h
      have eq := (square f x p i).1
        ((aff A (hAR.trans hRH) i ih).1 ((square f y p i).2 h))
      rw [ei, dark i ih] at eq
      contradiction
    have bound : w p + (w i + t) ≤ s := by
      by_cases ey : edge f y i = true
      · exact (addTwo w w₀ py₀ (Finset.mem_filter.mpr ⟨hHF ih, ey⟩) ne pW iw).trans by₀
      · have ey' : edge f (flip y {p}) i = true := by
          cases h : edge f y i <;> cases h' : edge f (flip y {p}) i <;> simp_all
        exact (addTwo w w₁ py₁ (Finset.mem_filter.mpr ⟨hHF ih, ey'⟩) ne pW iw).trans by₁
    omega
  have rootBudget : (∑ i ∈ star f x F, w i) ≤ s := by
    simpa only [emp] using budget ∅ (Finset.empty_subset F)
  have mateBudget : (∑ i ∈ star f (flip x {p}) F, w i) ≤ s :=
    budget {p} (Finset.singleton_subset_iff.mpr hpF)
  have mateP : p ∈ star f (flip x {p}) F :=
    Finset.mem_filter.mpr ⟨hpF, (back f x p).trans ep⟩
  have csum : w p + (∑ i ∈ C, w i) ≤ s :=
    (addOne w (fun _ h => Finset.mem_of_mem_erase h) hp pC).trans rootBudget
  have tsum : w p + (∑ i ∈ T, w i) ≤ s :=
    (addOne w (fun _ h => Finset.mem_filter.mpr
      ⟨hHF (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩) mateP pT).trans mateBudget
  have cSq : (∑ i ∈ C, w i ^ 2) ≤ w p * (s-w p) := by
    calc
      _ ≤ ∑ i ∈ C, w p * w i := Finset.sum_le_sum fun i hi => by
        simpa [pow_two] using Nat.mul_le_mul_right (w i) (largest i (Finset.mem_of_mem_erase hi))
      _ = w p * (∑ i ∈ C, w i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have tSq : (∑ i ∈ T, w i ^ 2) ≤ (s-w p-t) * (s-w p) := by
    calc
      _ ≤ ∑ i ∈ T, (s-w p-t) * w i := Finset.sum_le_sum fun i hi => by
        simpa [pow_two] using Nat.mul_le_mul_right (w i) (priceT i hi)
      _ = (s-w p-t) * (∑ i ∈ T, w i) := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have rootSq : (∑ i ∈ star f x F, w i ^ 2) = w p ^ 2 + ∑ i ∈ C, w i ^ 2 := by
    calc
      _ = ∑ i ∈ insert p C, w i ^ 2 := by rw [show insert p C = star f x F from Finset.insert_erase hp]
      _ = _ := by simp [pC]
  have first := discard B w load F H (star f x F) (by
    intro i hi hn
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  have second := discard B w load H R T (by
    intro i hi hn
    by_contra h
    exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩))
  rw [rootSq] at first
  have scores := allocation (w p) t (s-w p-t)
  rw [show t+(s-w p-t) = s-w p by omega, show w p+(s-w p) = s by omega] at scores
  refine ⟨R, hRF, pR, t, small, ?_⟩
  omega

end PivotPeel
```
