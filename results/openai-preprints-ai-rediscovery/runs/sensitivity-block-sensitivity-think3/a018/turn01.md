```lean
namespace HereditaryNoise

open scoped Classical

noncomputable def mass {I : Type} (U : Finset I) (w : Finset I → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, w A

def Odds {I : Type} (U : Finset I) (q : ℝ) (w : Finset I → ℝ) : Prop :=
  ∀ A ⊆ U, ∀ i ∈ U, i ∉ A → w (insert i A) ≤ q * w A

noncomputable def kept {I : Type} (f : (I → Bool) → Bool) (c : Bool)
    (x : I → Bool) (w : Finset I → ℝ) (A : Finset I) : ℝ :=
  if f (flip x A) = c then w A else 0

private theorem split_mass {I : Type} (i : I) (V : Finset I) (hi : i ∉ V)
    (w : Finset I → ℝ) :
    mass (insert i V) w = mass V w + mass V (fun A => w (insert i A)) := by
  classical
  have off (A : Finset I) (hA : A ∈ V.powerset) : i ∉ A :=
    fun h => hi (Finset.mem_powerset.mp hA h)
  have inj : Set.InjOn (fun A : Finset I => insert i A) ↑V.powerset := by
    intro A hA B hB he
    have e := congrArg (fun T : Finset I => T.erase i) he
    simpa [off A hA, off B hB] using e
  have dis : Disjoint V.powerset (V.powerset.image (fun A => insert i A)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hm
    obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hm
    exact off _ hA (Finset.mem_insert_self _ _)
  have parts : (insert i V).powerset =
      V.powerset ∪ V.powerset.image (fun A => insert i A) := by
    ext A
    constructor
    · intro hA
      have sub := Finset.mem_powerset.mp hA
      by_cases ha : i ∈ A
      · apply Finset.mem_union.mpr
        right
        refine Finset.mem_image.mpr ⟨A.erase i, Finset.mem_powerset.mpr ?_,
          Finset.insert_erase ha⟩
        intro j hj
        exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hj).2)).resolve_left
          (Finset.mem_erase.mp hj).1
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_powerset.mpr
        intro j hj
        exact (Finset.mem_insert.mp (sub hj)).resolve_left (fun e => ha (e ▸ hj))
    · intro hA
      rcases Finset.mem_union.mp hA with h | h
      · exact Finset.mem_powerset.mpr
          ((Finset.mem_powerset.mp h).trans (Finset.subset_insert _ _))
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_powerset.mpr
          (Finset.insert_subset_insert _ (Finset.mem_powerset.mp hB))
  unfold mass
  rw [parts, Finset.sum_union dis, Finset.sum_image inj]

private theorem cap {I : Type} (q : ℝ) (hq : 0 ≤ q) (w : Finset I → ℝ) :
    ∀ U : Finset I, Odds U q w → mass U w ≤ (1 + q) ^ U.card * w ∅ := by
  classical
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp [mass]
  | @insert i V hi ih =>
    intro ho
    have sub : V ⊆ insert i V := Finset.subset_insert _ _
    have rec := ih (fun A hA j hj hn => ho A (hA.trans sub) j (sub hj) hn)
    have one : mass V (fun A => w (insert i A)) ≤ q * mass V w := by
      unfold mass
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro A hA
      have h := Finset.mem_powerset.mp hA
      exact ho A (h.trans sub) i (Finset.mem_insert_self _ _) (fun hm => hi (h hm))
    calc
      mass (insert i V) w = mass V w + mass V (fun A => w (insert i A)) :=
        split_mass i V hi w
      _ ≤ mass V w + q * mass V w := add_le_add_left one _
      _ = (1 + q) * mass V w := by ring
      _ ≤ (1 + q) * ((1 + q) ^ V.card * w ∅) :=
        mul_le_mul_of_nonneg_left rec (by linarith)
      _ = _ := by simp [hi, pow_succ] <;> ring

private theorem flip_step {I : Type} (x : I → Bool) (i : I) (A : Finset I)
    (hi : i ∉ A) : flip (flip x {i}) A = flip x (insert i A) := by
  classical
  funext j
  by_cases e : j = i
  · subst j
    simp [flip, hi]
  · by_cases h : j ∈ A <;> simp [flip, e, h]

/-- At odds `q`, the base color retains at least a `1/(1+q)^s` fraction of
the mass. The odds bound survives conditioning on any downward-closed event:
zeroing the weights outside the event can only decrease the insertion odds.
In particular it applies to the extra coordinates after conditioning on the
*first* sensitive block contained in a random mask, in any fixed block order. -/
theorem hereditary_noise {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (c : Bool) (s : ℕ) (hs : ∀ y, f y = c → sensitivityAt f y ≤ s)
    (q : ℝ) (hq : 0 ≤ q) (U : Finset I) (x : I → Bool) (hx : f x = c)
    (w : Finset I → ℝ) (hw : ∀ A, 0 ≤ w A) (ho : Odds U q w) :
    mass U w ≤ (1 + q) ^ s * mass U (kept f c x w) := by
  classical
  by_cases hn : ∃ i ∈ U, f (flip x {i}) = c
  · obtain ⟨i, hi, he⟩ := hn
    let V := U.erase i
    have hv : V.card < U.card := Finset.card_erase_lt_of_mem hi
    have hab : i ∉ V := Finset.notMem_erase i U
    have eqU : insert i V = U := Finset.insert_erase hi
    have sub : V ⊆ U := Finset.erase_subset _ _
    have o₀ : Odds V q w :=
      fun A hA j hj h => ho A (hA.trans sub) j (sub hj) h
    have o₁ : Odds V q (fun A => w (insert i A)) := by
      intro A hA j hj h
      have ne : j ≠ i := fun e => hab (e ▸ hj)
      have hAU : insert i A ⊆ U := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hi
        · exact sub (hA ha)
      have v := ho (insert i A) hAU j (sub hj) (by simp [ne, h])
      simpa only [Finset.insert_comm i j] using v
    have b₀ := hereditary_noise f c s hs q hq V x hx w hw o₀
    have b₁ := hereditary_noise f c s hs q hq V (flip x {i}) he
      (fun A => w (insert i A)) (fun A => hw _) o₁
    have em : mass V (fun A => kept f c x w (insert i A)) =
        mass V (kept f c (flip x {i}) (fun A => w (insert i A))) := by
      apply Finset.sum_congr rfl
      intro A hA
      have ha : i ∉ A := fun h => hab (Finset.mem_powerset.mp hA h)
      simp only [kept, flip_step x i A ha]
    have e₀ := split_mass i V hab w
    have e₁ := split_mass i V hab (kept f c x w)
    rw [eqU] at e₀ e₁
    rw [e₀, e₁, em, mul_add]
    exact add_le_add b₀ b₁
  · have card : U.card ≤ s := by
      refine le_trans ?_ (hs x hx)
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hn ⟨i, hi, h.trans hx⟩⟩
    have fe : flip x (∅ : Finset I) = x := by funext j; simp [flip]
    have non (A : Finset I) : 0 ≤ kept f c x w A := by
      unfold kept
      split
      · exact hw A
      · exact le_rfl
    have hem : (∅ : Finset I) ∈ U.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    have cont : w ∅ ≤ mass U (kept f c x w) := by
      have z := Finset.single_le_sum (f := kept f c x w) (fun A _ => non A) hem
      simpa [mass, kept, fe, hx] using z
    calc
      mass U w ≤ (1 + q) ^ U.card * w ∅ := cap q hq w U ho
      _ ≤ (1 + q) ^ s * w ∅ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + q) card) (hw _)
      _ ≤ _ := mul_le_mul_of_nonneg_left cont (by positivity)
termination_by U.card
decreasing_by all_goals assumption

end HereditaryNoise
```
