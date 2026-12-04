```lean
namespace TraceReplay

variable {I : Type} [DecidableEq I]

private def predBad (T : Finset I) (F : Finset I → Bool) (c : Bool) : Finset T :=
  Finset.univ.filter fun i : T => F (T.erase i.val) ≠ c

private def stage (k : ℕ) (seed : Finset I → Bool) : ℕ → Finset I → Bool
  | 0 => seed
  | m + 1 => fun T =>
      if T.card ≤ 2 * k then seed T
      else decide ((predBad T (stage k seed m) true).card ≤ k)

/-- Reconstruct a candidate table using only its entries on layers `0` through `2*k`. -/
def build (k : ℕ) (seed : Finset I → Bool) (T : Finset I) : Bool :=
  stage k seed T.card T

private theorem build_rule (k : ℕ) (seed : Finset I → Bool) (T : Finset I) :
    build k seed T =
      if T.card ≤ 2 * k then seed T
      else decide ((predBad T (build k seed) true).card ≤ k) := by
  change stage k seed T.card T = _
  cases e : T.card with
  | zero => simp [stage]
  | succ m =>
    have same : predBad T (stage k seed m) true = predBad T (build k seed) true := by
      ext i
      have hi : (T.erase i.val).card = m := by
        simp [Finset.card_erase_of_mem i.property, e]
      simp only [predBad, Finset.mem_filter, Finset.mem_univ, true_and, build, hi]
    simp only [stage, same, e]

theorem build_on_trace (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (h : T.card ≤ 2 * k) : build k seed T = seed T := by
  rw [build_rule, if_pos h]

private theorem forced (k : ℕ) (seed : Finset I → Bool) (T : Finset I)
    (h : 2 * k < T.card) (c : Bool) (hc : (predBad T (build k seed) c).card ≤ k) :
    build k seed T = c := by
  rw [build_rule, if_neg (Nat.not_le_of_gt h)]
  cases c with
  | true => simp [hc]
  | false =>
    have hn : ¬ (predBad T (build k seed) true).card ≤ k := by
      intro ht
      have sub : (Finset.univ : Finset T) ⊆
          predBad T (build k seed) false ∪ predBad T (build k seed) true := by
        intro i _
        cases hi : build k seed (T.erase i.val) <;> simp [predBad, hi]
      have sz := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, Fintype.card_coe] at sz
      omega
    simp [hn]

noncomputable def zeros (T : Finset I) (x : T → Bool) : Finset I := by
  classical
  exact T.filter fun a => ∃ h : a ∈ T, x ⟨a, h⟩ = false

noncomputable def face (F : Finset I → Bool) (T : Finset I) (x : T → Bool) : Bool :=
  F (zeros T x)

private theorem zeros_sub (T : Finset I) (x : T → Bool) : zeros T x ⊆ T :=
  Finset.filter_subset _ _

private theorem in_zeros (T : Finset I) (x : T → Bool) {a : I} (ha : a ∈ T) :
    a ∈ zeros T x ↔ x ⟨a, ha⟩ = false := by
  classical
  constructor
  · intro h
    obtain ⟨_, hv⟩ := (Finset.mem_filter.mp h).2
    exact hv
  · intro h
    exact Finset.mem_filter.mpr ⟨ha, ha, h⟩

private theorem zeros_origin (T : Finset I) : zeros T (fun _ => false) = T := by
  apply Finset.Subset.antisymm (zeros_sub ..)
  intro a ha
  exact (in_zeros _ _ ha).mpr rfl

private theorem zeros_single_flip (T : Finset I) (i : T) :
    zeros T (flip (fun _ => false) {i}) = T.erase i.val := by
  classical
  ext a
  by_cases ha : a ∈ T
  · rw [in_zeros _ _ ha]
    by_cases e : a = i.val
    · subst a
      simp [flip]
    · have ne : (⟨a, ha⟩ : T) ≠ i := fun h => e (congrArg Subtype.val h)
      simp [flip, ne, e, ha]
  · exact iff_of_false (fun h => ha (zeros_sub _ _ h))
      (fun h => ha (Finset.mem_erase.mp h).2)

private theorem erase_facet (F : Finset I → Bool) (T : Finset I) (k : ℕ)
    (x : T → Bool) (i : T) (hx : x i = true)
    (H : sensitivity (face F (T.erase i.val)) ≤ k) :
    ((Finset.univ.filter fun j : T => face F T (flip x {j}) ≠ face F T x).erase i).card ≤ k := by
  classical
  let U := T.erase i.val
  let emb : U ↪ T :=
    ⟨fun b => ⟨b.val, (Finset.mem_erase.mp b.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg Subtype.val h)⟩
  let y : U → Bool := fun b => x (emb b)
  have sync (v : T → Bool) (hv : v i = true) :
      zeros U (fun b => v (emb b)) = zeros T v := by
    apply Finset.Subset.antisymm
    · intro a ha
      have hu := zeros_sub U _ ha
      have ht := (Finset.mem_erase.mp hu).2
      exact (in_zeros T _ ht).mpr ((in_zeros U _ hu).mp ha)
    · intro a ha
      have ht := zeros_sub T v ha
      have hh := (in_zeros T v ht).mp ha
      have hn : a ≠ i.val := by
        intro he
        subst a
        change v i = false at hh
        simp [hv] at hh
      have hu : a ∈ U := Finset.mem_erase.mpr ⟨hn, ht⟩
      exact (in_zeros U _ hu).mpr hh
  have commute (a : U) :
      (fun b => flip x {emb a} (emb b)) = flip y {a} := by
    funext b
    by_cases e : b = a
    · subst b
      simp [flip, y]
    · have he : emb b ≠ emb a := fun h => e (emb.injective h)
      simp [flip, y, e, he]
  let Z := Finset.univ.filter fun a : U => face F U (flip y {a}) ≠ face F U y
  have cap : Z.card ≤ k :=
    (show sensitivityAt (face F U) y ≤ sensitivity (face F U) from
      Finset.le_sup (f := sensitivityAt (face F U)) (Finset.mem_univ y)).trans H
  apply le_trans (Finset.card_le_card (t := Z.image emb) ?_) (Finset.card_image_le.trans cap)
  intro j hj
  obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hj
  have hn : j.val ≠ i.val := fun h => hne (Subtype.ext h)
  let a : U := ⟨j.val, Finset.mem_erase.mpr ⟨hn, j.property⟩⟩
  have ha : emb a = j := rfl
  have ht : flip x {emb a} i = true := by simp [flip, ha, Ne.symm hne, hx]
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ha⟩
  change F (zeros U (flip y {a})) ≠ F (zeros U y)
  rw [← commute a, sync _ ht, sync x hx, ha]
  exact (Finset.mem_filter.mp hd).2

/-- A seed for a cap-`k` table can be replayed in arbitrary dimension. It suffices
to check the explicitly reconstructed tables on faces of at most `(k+1)^2` coordinates.
In particular, no guesses for the upper layers are needed. -/
theorem replay_of_small_faces (k : ℕ) (seed : Finset I → Bool)
    (check : ∀ T : Finset I, T.card ≤ (k + 1)^2 →
      sensitivity (face (build k seed) T) ≤ k) :
    ∀ T : Finset I, sensitivity (face (build k seed) T) ≤ k := by
  classical
  let F := build k seed
  suffices main : ∀ n : ℕ, ∀ T : Finset I, T.card = n → sensitivity (face F T) ≤ k from
    fun T => main T.card T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT
    by_cases small : T.card ≤ (k + 1)^2
    · exact check T small
    have big : (k + 1)^2 < Fintype.card T := by
      rw [Fintype.card_coe]
      omega
    have prev (i : T) : sensitivity (face F (T.erase i.val)) ≤ k := by
      apply ih (T.erase i.val).card _ _ rfl
      rw [← hT]
      exact Finset.card_lt_card (Finset.erase_ssubset i.property)
    obtain ⟨g, agree, hg⟩ := CornerFill.fill_origin_of_positive_facets k big (face F T)
      (fun x i hi => erase_facet F T k x i hi (prev i))
    let o : T → Bool := fun _ => false
    let c := g o
    have hg₀ : sensitivityAt g o ≤ k :=
      (Finset.le_sup (f := sensitivityAt g) (Finset.mem_univ o)).trans hg
    have eq : predBad T F c =
        Finset.univ.filter fun i : T => g (flip o {i}) ≠ g o := by
      ext i
      have hn : flip o {i} ≠ o := by
        intro he
        simpa [o, flip] using congrFun he i
      have he := agree (flip o {i}) hn
      change g (flip o {i}) = F (zeros T (flip (fun _ => false) {i})) at he
      rw [zeros_single_flip] at he
      simp only [predBad, Finset.mem_filter, Finset.mem_univ, true_and, he, c]
    have hc : (predBad T F c).card ≤ k := by
      rw [eq]
      exact hg₀
    have high : 2*k < T.card := by
      have hlt : (k + 1)^2 < T.card := Nat.lt_of_not_ge small
      nlinarith [Nat.zero_le (k*k)]
    have pick := forced k seed T high c hc
    have same : face F T = g := by
      funext x
      by_cases hx : x = o
      · subst x
        change F (zeros T (fun _ => false)) = c
        rw [zeros_origin]
        exact pick
      · exact (agree x hx).symm
    rw [same]
    exact hg

end TraceReplay
```
