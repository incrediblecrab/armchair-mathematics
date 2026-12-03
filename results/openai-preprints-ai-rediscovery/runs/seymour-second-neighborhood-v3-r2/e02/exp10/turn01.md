```lean
namespace RobustSix

set_option maxRecDepth 16384
set_option maxHeartbeats 0

-- Bands 0, 1, 2, 3, 4 are respectively {v}, {a}, T, B, C.
def band (i : Fin 16) : Nat :=
  if i.val < 2 then i.val else if i.val < 7 then 2 else if i.val < 12 then 3 else 4

def step5 (i j : Fin 16) : Nat := (j.val + 5 - i.val) % 5

def base (i j : Fin 16) : Bool :=
  let x := band i
  let y := band j
  ((x == 0) && ((y == 1) || (y == 2))) ||
  ((x == 1) && (y == 2)) ||
  (((x == 1) || (x == 2)) && (y == 3)) ||
  ((x == 3) && (y == 4)) ||
  ((x == 4) && ((y == 1) || (y == 2))) ||
  ((x == y) && ((x == 2) || (x == 3)) && ((step5 i j == 1) || (step5 i j == 2)))

def mayDrop (i j : Fin 16) : Bool :=
  ((band i == 2) && (band j == 3)) ||
  ((band i == 3) && (band j == 4)) ||
  ((band i == 4) && (band j == 2))

-- Each band is the source of only one deletable block and the target of only
-- one. Thus row/column uniqueness allows independent matchings in all three.
structure Matching (d : Fin 16 → Fin 16 → Prop) : Prop where
  allowed : ∀ {i j}, d i j → mayDrop i j = true
  row : ∀ {i j k}, d i j → d i k → j = k
  col : ∀ {i j k}, d i k → d j k → i = j

def graph (d : Fin 16 → Fin 16 → Prop) (i j : Fin 16) : Prop :=
  base i j = true ∧ ¬ d i j

def weight (i : Fin 16) : Nat :=
  if band i = 2 ∨ band i = 3 then 4 else if band i = 4 then 5 else 0

def target (i j : Fin 16) : Bool :=
  let x := band i
  let y := band j
  ((x == 2) && (y == 4)) ||
  ((x == 3) && ((y == 1) || (y == 2))) ||
  ((x == 4) && (y == 3)) ||
  ((x == y) && ((x == 2) || (x == 3)) && ((step5 i j == 3) || (step5 i j == 4)))

private theorem baseAsym :
    ∀ i j : Fin 16, base i j = true → base j i ≠ true := by decide

theorem oriented (d : Fin 16 → Fin 16 → Prop) : IsOriented (graph d) :=
  ⟨fun i h => baseAsym i i h.1 h.1, fun {i j} h e => baseAsym i j h.1 e.1⟩

private def pivot (i : Fin 16) : Fin 16 :=
  if band i = 2 then 7 else if band i = 3 then 12 else 2

private def lanes (p : Fin 16) : Finset (Fin 16) := {p, p + 1, p + 2, p + 3}

private theorem detours : ∀ i j : Fin 16, target i j = true →
    j ≠ i ∧ base i j ≠ true ∧
    ((∃ k : Fin 16, base i k = true ∧ mayDrop i k ≠ true ∧
                     base k j = true ∧ mayDrop k j ≠ true) ∨
     (∀ k ∈ lanes (pivot i), base i k = true ∧ base k j = true)) := by
  decide

private theorem avoid {d : Fin 16 → Fin 16 → Prop} (h : Matching d) (i j p : Fin 16) :
    ∃ k ∈ lanes p, ¬ d i k ∧ ¬ d k j := by
  classical
  have distinct : ∀ x : Fin 16, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 2 := by decide
  obtain ⟨h01, h02, h12⟩ := distinct p
  by_cases a : d i p
  · have b : ¬ d i (p + 1) := fun e => h01 (h.row a e)
    have c : ¬ d i (p + 2) := fun e => h02 (h.row a e)
    by_cases f : d (p + 1) j
    · exact ⟨p + 2, by simp [lanes], c, fun e => h12 (h.col f e)⟩
    · exact ⟨p + 1, by simp [lanes], b, f⟩
  · by_cases f : d p j
    · have b : ¬ d (p + 1) j := fun e => h01 (h.col f e)
      have c : ¬ d (p + 2) j := fun e => h02 (h.col f e)
      by_cases g : d i (p + 1)
      · exact ⟨p + 2, by simp [lanes], fun e => h12 (h.row g e), c⟩
      · exact ⟨p + 1, by simp [lanes], g, b⟩
    · exact ⟨p, by simp [lanes], a, f⟩

theorem second_survives {d : Fin 16 → Fin 16 → Prop} (h : Matching d)
    {i j : Fin 16} (ht : target i j = true) : j ∈ secondNeighbors (graph d) i := by
  obtain ⟨hne, hn, paths⟩ := detours i j ht
  apply (template_mem_secondNeighbors _ _ _).2
  refine ⟨hne, fun e => hn e.1, ?_⟩
  rcases paths with ⟨k, e, he, f, hf⟩ | many
  · exact ⟨k, ⟨e, fun z => he (h.allowed z)⟩, ⟨f, fun z => hf (h.allowed z)⟩⟩
  · obtain ⟨k, hk, ha, hb⟩ := avoid h i j (pivot i)
    obtain ⟨e, f⟩ := many k hk
    exact ⟨k, ⟨e, ha⟩, ⟨f, hb⟩⟩

private theorem balance : ∀ j : Fin 16,
    (∑ i : Fin 16, if base i j = true then weight i else 0) =
    (∑ i : Fin 16, if target i j = true then weight i else 0) := by decide

theorem certificate {d : Fin 16 → Fin 16 → Prop} (h : Matching d) (j : Fin 16) :
    (∑ i : Fin 16, if j ∈ firstNeighbors (graph d) i then weight i else 0) ≤
    (∑ i : Fin 16, if j ∈ secondNeighbors (graph d) i then weight i else 0) := by
  calc
    _ ≤ ∑ i : Fin 16, if base i j = true then weight i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hf : j ∈ firstNeighbors (graph d) i
      · have e : graph d i j := by simpa [firstNeighbors] using hf
        simp [hf, e.1]
      · simp [hf]
    _ = ∑ i : Fin 16, if target i j = true then weight i else 0 := balance j
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases ht : target i j = true
      · simp [ht, second_survives h ht]
      · simp [ht]

theorem matching_good {d : Fin 16 → Fin 16 → Prop} (h : Matching d) :
    ∃ i, (firstNeighbors (graph d) i).card ≤ (secondNeighbors (graph d) i).card := by
  simpa using weighted_good_of_template_certificate
    (firstNeighbors (graph d)) (secondNeighbors (graph d)) (fun _ => 1) weight
    ⟨(2 : Fin 16), by decide⟩ (certificate h)

theorem matching_blowup_good {d : Fin 16 → Fin 16 → Prop} (h : Matching d)
    (F : Fin 16 → Type) [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)] :
    ∃ v, (firstNeighbors (templateBlowup F (graph d)) v).card ≤
         (secondNeighbors (templateBlowup F (graph d)) v).card :=
  templateBlowup_good_of_certificate F (graph d) (oriented d) weight
    ⟨(2 : Fin 16), by decide⟩ (certificate h)

end RobustSix
```
