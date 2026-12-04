```lean
/-- Joining repair windows along one coordinate takes the intersection in
the other coordinate. Thus the resulting product still has a one-fold cover. -/
def repairJoin {α β : Type*} (alongX : Bool) (p q : Set α × Set β) :
    Set α × Set β :=
  if alongX then (p.1 ∪ q.1, p.2 ∩ q.2) else (p.1 ∩ q.1, p.2 ∪ q.2)

def repairPairMenu {α β : Type*} (p q : Set α × Set β) :=
  [p, q, repairJoin true p q, repairJoin false p q]

def repairLeadMenu {α β : Type*} (p q r : Set α × Set β) :=
  p :: ((repairPairMenu q r).map (repairJoin true p) ++
        (repairPairMenu q r).map (repairJoin false p))

def repairThreeMenu {α β : Type*} (p q r : Set α × Set β) :=
  repairLeadMenu p q r ++ (repairLeadMenu q p r ++ repairLeadMenu r p q)

private theorem repairPair_complete {α β : Type*} (p q : Set α × Set β)
    {X : Set α} {Y : Set β} (hx : X.Nonempty) (hy : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y,
      (x ∈ p.1 ∧ y ∈ p.2) ∨ (x ∈ q.1 ∧ y ∈ q.2)) :
    ∃ s ∈ repairPairMenu p q, X ⊆ s.1 ∧ Y ⊆ s.2 := by
  classical
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  by_cases hxp : X ⊆ p.1
  · by_cases hyp : Y ⊆ p.2
    · exact ⟨p, by simp [repairPairMenu], hxp, hyp⟩
    obtain ⟨v, hv, hvp⟩ := Set.not_subset.mp hyp
    refine ⟨repairJoin false p q, by simp [repairPairMenu], ?_, ?_⟩
    · intro x hx'
      exact ⟨hxp hx', ((h x hx' v hv).resolve_left (fun H => hvp H.2)).1⟩
    · intro y hy'
      exact (h a ha y hy').elim (fun H => Or.inl H.2) (fun H => Or.inr H.2)
  · obtain ⟨u, hu, hup⟩ := Set.not_subset.mp hxp
    have hyq : Y ⊆ q.2 := fun y hy' =>
      ((h u hu y hy').resolve_left (fun H => hup H.1)).2
    by_cases hxq : X ⊆ q.1
    · exact ⟨q, by simp [repairPairMenu], hxq, hyq⟩
    obtain ⟨v, hv, hvq⟩ := Set.not_subset.mp hxq
    refine ⟨repairJoin true p q, by simp [repairPairMenu], ?_, ?_⟩
    · intro x hx'
      exact (h x hx' b hb).elim (fun H => Or.inl H.1) (fun H => Or.inr H.1)
    · intro y hy'
      exact ⟨((h v hv y hy').resolve_right (fun H => hvq H.1)).2, hyq hy'⟩

private theorem repairLead_complete {α β : Type*} (p q r : Set α × Set β)
    {X : Set α} {Y : Set β} (hx : X.Nonempty) (hy : Y.Nonempty)
    (h : ∀ x ∈ X, ∀ y ∈ Y, (x ∈ p.1 ∧ y ∈ p.2) ∨
      (x ∈ q.1 ∧ y ∈ q.2) ∨ (x ∈ r.1 ∧ y ∈ r.2))
    (span : X ⊆ p.1 ∨ Y ⊆ p.2) :
    ∃ s ∈ repairLeadMenu p q r, X ⊆ s.1 ∧ Y ⊆ s.2 := by
  classical
  rcases span with hxp | hyp
  · by_cases hyp : Y ⊆ p.2
    · exact ⟨p, by simp [repairLeadMenu], hxp, hyp⟩
    obtain ⟨v, hv, hvp⟩ := Set.not_subset.mp hyp
    obtain ⟨s, hs, hxs, hys⟩ := repairPair_complete q r hx
      (show (Y \ p.2).Nonempty from ⟨v, hv, hvp⟩)
      (fun x hx' y hy' => (h x hx' y hy'.1).resolve_left (fun H => hy'.2 H.2))
    refine ⟨repairJoin false p s, ?_, fun x hx' => ⟨hxp hx', hxs hx'⟩, ?_⟩
    · simp only [repairLeadMenu, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr ⟨s, hs, rfl⟩)
    · intro y hy'
      by_cases hp : y ∈ p.2
      · exact Or.inl hp
      · exact Or.inr (hys ⟨hy', hp⟩)
  · by_cases hxp : X ⊆ p.1
    · exact ⟨p, by simp [repairLeadMenu], hxp, hyp⟩
    obtain ⟨u, hu, hup⟩ := Set.not_subset.mp hxp
    obtain ⟨s, hs, hxs, hys⟩ := repairPair_complete q r
      (show (X \ p.1).Nonempty from ⟨u, hu, hup⟩) hy
      (fun x hx' y hy' => (h x hx'.1 y hy').resolve_left (fun H => hx'.2 H.1))
    refine ⟨repairJoin true p s, ?_, ?_, fun y hy' => ⟨hyp hy', hys hy'⟩⟩
    · simp only [repairLeadMenu, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
    · intro x hx'
      by_cases hp : x ∈ p.1
      · exact Or.inl hp
      · exact Or.inr (hxs ⟨hx', hp⟩)

private theorem repairLead_sound {α β : Type*} (p q r s : Set α × Set β)
    (hs : s ∈ repairLeadMenu p q r) {x : α} {y : β}
    (hx : x ∈ s.1) (hy : y ∈ s.2) :
    (x ∈ p.1 ∧ y ∈ p.2) ∨ (x ∈ q.1 ∧ y ∈ q.2) ∨ (x ∈ r.1 ∧ y ∈ r.2) := by
  simp [repairLeadMenu, repairPairMenu] at hs
  rcases hs with h | h | h | h | h | h | h | h | h <;>
    subst s <;> simp [repairJoin] at hx hy <;> tauto

/-- Exact gap products for three oblique repairs on a horizontal slice.
Only the first-coordinate windows need to be intervals; the gaps `X,Y`
can be disconnected. The fixed menu uses each repair at most once per
expression. In particular no fractional or majority window is needed. -/
theorem threeRepair_readOnce_exact {β : Type*} (p q r : Set ℝ × Set β)
    (hi : ∀ s ∈ [p, q, r], ∀ a ∈ s.1, ∀ b ∈ s.1, Set.Icc a b ⊆ s.1)
    {X : Set ℝ} {Y : Set β} (hx : X.Nonempty) (hy : Y.Nonempty) :
    (∀ x ∈ X, ∀ y ∈ Y, (x ∈ p.1 ∧ y ∈ p.2) ∨
      (x ∈ q.1 ∧ y ∈ q.2) ∨ (x ∈ r.1 ∧ y ∈ r.2)) ↔
    ∃ s ∈ repairThreeMenu p q r, X ⊆ s.1 ∧ Y ⊆ s.2 := by
  classical
  constructor
  · intro h
    have lead (a b c : Set ℝ × Set β)
        (hh : ∀ x ∈ X, ∀ y ∈ Y, (x ∈ a.1 ∧ y ∈ a.2) ∨
          (x ∈ b.1 ∧ y ∈ b.2) ∨ (x ∈ c.1 ∧ y ∈ c.2))
        (hm : ∀ s ∈ repairLeadMenu a b c, s ∈ repairThreeMenu p q r)
        (sp : X ⊆ a.1 ∨ Y ⊆ a.2) :
        ∃ s ∈ repairThreeMenu p q r, X ⊆ s.1 ∧ Y ⊆ s.2 := by
      obtain ⟨s, hs, H⟩ := repairLead_complete a b c hx hy hh sp
      exact ⟨s, hm s hs, H⟩
    by_cases hp : X ⊆ p.1 ∨ Y ⊆ p.2
    · exact lead p q r h (fun s hs => by simp [repairThreeMenu, hs]) hp
    by_cases hq : X ⊆ q.1 ∨ Y ⊆ q.2
    · apply lead q p r _ (fun s hs => by simp [repairThreeMenu, hs]) hq
      intro x hx' y hy'
      have H := h x hx' y hy'
      tauto
    by_cases hr : X ⊆ r.1 ∨ Y ⊆ r.2
    · apply lead r p q _ (fun s hs => by simp [repairThreeMenu, hs]) hr
      intro x hx' y hy'
      have H := h x hx' y hy'
      tauto
    exfalso
    obtain ⟨a, ha, hap⟩ := Set.not_subset.mp (not_or.mp hp).1
    obtain ⟨b, hb, hbq⟩ := Set.not_subset.mp (not_or.mp hq).1
    obtain ⟨c, hc, hcr⟩ := Set.not_subset.mp (not_or.mp hr).1
    obtain ⟨u, hu, hup⟩ := Set.not_subset.mp (not_or.mp hp).2
    obtain ⟨v, hv, hvq⟩ := Set.not_subset.mp (not_or.mp hq).2
    obtain ⟨w, hw, hwr⟩ := Set.not_subset.mp (not_or.mp hr).2
    have ha' : a ∈ q.1 ∧ a ∈ r.1 := by
      have H := h a ha v hv
      have J := h a ha w hw
      tauto
    have hb' : b ∈ p.1 ∧ b ∈ r.1 := by
      have H := h b hb u hu
      have J := h b hb w hw
      tauto
    have hc' : c ∈ p.1 ∧ c ∈ q.1 := by
      have H := h c hc u hu
      have J := h c hc v hv
      tauto
    rcases le_total a b with hab | hba
    · rcases le_total b c with hbc | hcb
      · exact hbq (hi q (by simp) a ha'.1 c hc'.2 ⟨hab, hbc⟩)
      · rcases le_total a c with hac | hca
        · exact hcr (hi r (by simp) a ha'.2 b hb'.2 ⟨hac, hcb⟩)
        · exact hap (hi p (by simp) c hc'.1 b hb'.1 ⟨hca, hab⟩)
    · rcases le_total a c with hac | hca
      · exact hap (hi p (by simp) b hb'.1 c hc'.1 ⟨hba, hac⟩)
      · rcases le_total b c with hbc | hcb
        · exact hcr (hi r (by simp) b hb'.2 a ha'.2 ⟨hbc, hca⟩)
        · exact hbq (hi q (by simp) c hc'.2 a ha'.1 ⟨hcb, hba⟩)
  · rintro ⟨s, hs, hxs, hys⟩ x hx' y hy'
    simp only [repairThreeMenu, List.mem_append] at hs
    rcases hs with hs | hs | hs
    · exact repairLead_sound p q r s hs (hxs hx') (hys hy')
    · have H := repairLead_sound q p r s hs (hxs hx') (hys hy')
      tauto
    · have H := repairLead_sound r p q s hs (hxs hx') (hys hy')
      tauto
```
