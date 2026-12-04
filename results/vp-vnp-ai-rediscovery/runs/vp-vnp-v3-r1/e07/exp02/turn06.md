```lean
noncomputable section
open scoped Classical

abbrev TgLit (W : Type) := W × Bool
abbrev TgTriple (W : Type) := TgLit W × TgLit W × TgLit W

def tgHit {W : Type} (e : W → Bool) (c : TgTriple W) : Prop :=
  e c.1.1 = c.1.2 ∨ e c.2.1.1 = c.2.1.2 ∨ e c.2.2.1 = c.2.2.2

def tgTable (W F : Type) [Fintype W] [CommRing F] :
    MvPolynomial (W ⊕ TgTriple W) F :=
  ∑ e : W → Bool,
    (∏ i : W, if e i then X (.inl i) else 1) *
    ∏ c : TgTriple W, if tgHit e c then 1 else 1 - X (.inr c)

def tgWeight {W F V : Type} [CommRing F] (w : W → F ⊕ V) (i : W) :
    MvPolynomial V F := (w i).elim C X

def tgCoords {W F V : Type} [CommRing F] (S : Finset (TgTriple W)) (w : W → F ⊕ V) :
    W ⊕ TgTriple W → MvPolynomial V F :=
  Sum.elim (tgWeight w) (fun c => if c ∈ S then 1 else 0)

def tgFiltered {W F V : Type} [Fintype W] [CommRing F] (S : Finset (TgTriple W))
    (w : W → F ⊕ V) : MvPolynomial V F :=
  ∑ e : W → Bool, if ∀ c ∈ S, tgHit e c then
    ∏ i : W, if e i then tgWeight w i else 1 else 0

theorem tgMask_eq {A K : Type} [CommRing A] [Fintype K] [DecidableEq K]
    (S : Finset K) (ok : K → Prop) [DecidablePred ok] :
    (∏ c : K, if ok c then (1 : A) else 1 - (if c ∈ S then 1 else 0)) =
      if ∀ c ∈ S, ok c then 1 else 0 := by
  by_cases h : ∀ c ∈ S, ok c
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro c _
    by_cases hc : c ∈ S
    · simp [h c hc]
    · simp [hc]
  · rw [if_neg h]
    push Not at h
    obtain ⟨c, hc, hn⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc, hn])

theorem tgTable_projection {W F V : Type} [Fintype W] [CommRing F]
    (S : Finset (TgTriple W)) (w : W → F ⊕ V) :
    aeval (tgCoords S w) (tgTable W F) = tgFiltered S w := by
  rw [tgTable, map_sum, tgFiltered]
  apply Finset.sum_congr rfl
  intro e _
  have ht (i : W) :
      aeval (tgCoords S w)
        (if e i then (X (.inl i) : MvPolynomial (W ⊕ TgTriple W) F) else 1) =
        if e i then tgWeight w i else 1 := by
    cases he : e i <;> simp [tgCoords]
  have hc (c : TgTriple W) :
      aeval (tgCoords S w)
        (if tgHit e c then 1 else 1 - (X (.inr c) : MvPolynomial (W ⊕ TgTriple W) F)) =
        if tgHit e c then 1 else 1 - (if c ∈ S then 1 else 0) := by
    by_cases h : tgHit e c <;> simp [h, tgCoords]
  simp only [map_mul, map_prod, ht, hc]
  rw [tgMask_eq (A := MvPolynomial V F) S (tgHit e)]
  by_cases h : ∀ c ∈ S, tgHit e c
  · simp only [if_pos h, mul_one]
  · simp only [if_neg h, mul_zero]

theorem tgCoords_var_or_const {W F V : Type} [CommRing F] (S : Finset (TgTriple W))
    (w : W → F ⊕ V) (j : W ⊕ TgTriple W) :
    (∃ v : V, tgCoords S w j = X v) ∨ (∃ a : F, tgCoords S w j = C a) := by
  cases j with
  | inl i =>
    cases h : w i with
    | inl a => exact Or.inr ⟨a, by simp [tgCoords, tgWeight, h]⟩
    | inr v => exact Or.inl ⟨v, by simp [tgCoords, tgWeight, h]⟩
  | inr c =>
    by_cases h : c ∈ S
    · exact Or.inr ⟨1, by simp [tgCoords, h]⟩
    · exact Or.inr ⟨0, by simp [tgCoords, h]⟩

def tgLift {W U : Type} (f : W → U) (c : TgTriple W) : TgTriple U :=
  ((f c.1.1, c.1.2), (f c.2.1.1, c.2.1.2), (f c.2.2.1, c.2.2.2))

def tgCopyClause {W J : Type} (src : J → W) (p : J × Bool) : TgTriple (W ⊕ J) :=
  ((.inl (src p.1), !p.2), (.inr p.1, p.2), (.inr p.1, p.2))

def tgCopied {W J : Type} [Fintype J] (S : Finset (TgTriple W)) (src : J → W) :
    Finset (TgTriple (W ⊕ J)) :=
  S.image (tgLift (Sum.inl : W → W ⊕ J)) ∪ Finset.univ.image (tgCopyClause src)

theorem tgCopied_spec {W J : Type} [Fintype J] (S : Finset (TgTriple W)) (src : J → W)
    (s : W ⊕ J → Bool) :
    (∀ c ∈ tgCopied S src, tgHit s c) ↔
    (∀ c ∈ S, tgHit (fun i => s (.inl i)) c) ∧ ∀ j, s (.inr j) = s (.inl (src j)) := by
  constructor
  · intro h
    refine ⟨fun c hc => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)), ?_⟩
    intro j
    have hh := h _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (tgCopyClause src) (Finset.mem_univ (j, s (.inl (src j))))))
    cases hb : s (.inl (src j)) <;> simpa [tgCopyClause, tgHit, hb] using hh
  · rintro ⟨h, hc⟩ c hm
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
      exact h d hd
    · obtain ⟨⟨j, b⟩, _, rfl⟩ := Finset.mem_image.mp hm
      cases b <;> cases hb : s (.inl (src j)) <;> simp [tgHit, tgCopyClause, hc, hb]

theorem tgUniqueSum {A B R : Type} [Fintype A] [Fintype B] [AddCommMonoid R]
    (read : B → A) (ext : A → B) (good : B → Prop) (ok : A → Prop) (wt : B → R)
    (hf : ∀ a b, good b ∧ read b = a ↔ b = ext a ∧ ok a) :
    (∑ b, if good b then wt b else 0) = ∑ a, if ok a then wt (ext a) else 0 := by
  calc
    _ = ∑ b, ∑ a, if good b ∧ read b = a then wt b else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : good b <;> simp [h]
    _ = ∑ a, ∑ b, if good b ∧ read b = a then wt b else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : ok a <;> simp [hf, h]

def tgCopyTags {W J F V : Type} [CommRing F] (w : J → F ⊕ V) : W ⊕ J → F ⊕ V :=
  Sum.elim (fun _ => .inl 1) w

theorem tgWeightedVerifier {I W J F V : Type} [Fintype I] [Fintype W] [Fintype J] [CommRing F]
    (S : Finset (TgTriple W)) (base : I → W) (run : (I → Bool) → W → Bool)
    (ok : (I → Bool) → Prop) (src : J → W) (w : J → F ⊕ V)
    (hf : ∀ a s, (∀ c ∈ S, tgHit s c) ∧ (fun i => s (base i)) = a ↔ s = run a ∧ ok a) :
    aeval (tgCoords (tgCopied S src) (tgCopyTags w)) (tgTable (W ⊕ J) F) =
      ∑ a : I → Bool, if ok a then
        ∏ j : J, if run a (src j) then tgWeight w j else 1 else 0 := by
  letI : DecidableEq (W ⊕ J) := fun x y => Classical.propDecidable (x = y)
  let read (s : W ⊕ J → Bool) : I → Bool := fun i => s (.inl (base i))
  let ext (a : I → Bool) : W ⊕ J → Bool := Sum.elim (run a) (fun j => run a (src j))
  let wt (s : W ⊕ J → Bool) : MvPolynomial V F :=
    ∏ i, if s i then tgWeight (tgCopyTags (W := W) w) i else 1
  have hs (a : I → Bool) (s : W ⊕ J → Bool) :
      (∀ c ∈ tgCopied S src, tgHit s c) ∧ read s = a ↔ s = ext a ∧ ok a := by
    rw [tgCopied_spec]
    constructor
    · rintro ⟨⟨hv, hc⟩, hb⟩
      obtain ⟨he, ha⟩ := (hf a (fun i => s (.inl i))).mp ⟨hv, hb⟩
      refine ⟨funext fun z => ?_, ha⟩
      cases z with
      | inl i => exact congrFun he i
      | inr j => exact (hc j).trans (congrFun he _)
    · rintro ⟨rfl, ha⟩
      obtain ⟨hv, hb⟩ := (hf a (run a)).mpr ⟨rfl, ha⟩
      exact ⟨⟨hv, fun _ => rfl⟩, hb⟩
  rw [tgTable_projection, tgFiltered]
  change (∑ s, if ∀ c ∈ tgCopied S src, tgHit s c then wt s else 0) = _
  rw [tgUniqueSum read ext (fun s => ∀ c ∈ tgCopied S src, tgHit s c) ok wt hs]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : ok a <;> simp [ha, wt, ext, Fintype.prod_sum_type, tgCopyTags, tgWeight]

theorem tgComputes_projection {W F V : Type} [CommRing F] (m : W → MvPolynomial V F)
    (hm : ∀ j, (∃ v, m j = X v) ∨ (∃ c, m j = C c))
    {p : MvPolynomial W F} {s : ℕ} (hp : Computes p s) : Computes (aeval m p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => aeval m (l i), ?_, k, hk, congrArg (aeval m) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hu⟩
  · rcases hm v with ⟨j, hj⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨j, by simp [hv, hj]⟩
    · exact Or.inr (Or.inl ⟨c, by simp [hv, hc]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hu]⟩))

theorem tgVerifier_computes {I W J F V : Type} [Fintype I] [Fintype W] [Fintype J] [CommRing F]
    (S : Finset (TgTriple W)) (base : I → W) (run : (I → Bool) → W → Bool)
    (ok : (I → Bool) → Prop) (src : J → W) (w : J → F ⊕ V)
    (hf : ∀ a s, (∀ c ∈ S, tgHit s c) ∧ (fun i => s (base i)) = a ↔ s = run a ∧ ok a)
    {k : ℕ} (hc : Computes (tgTable (W ⊕ J) F) k) :
    Computes (∑ a : I → Bool, if ok a then
      ∏ j : J, if run a (src j) then tgWeight w j else 1 else 0) k := by
  rw [← tgWeightedVerifier S base run ok src w hf]
  exact tgComputes_projection _ (tgCoords_var_or_const _ _) hc

end
```
