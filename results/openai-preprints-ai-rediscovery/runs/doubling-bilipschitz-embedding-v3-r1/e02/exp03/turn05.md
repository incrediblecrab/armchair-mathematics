```lean
namespace DemandTest

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def lengths : List (X × X) → ℝ
  | [] => 0
  | p :: t => dist p.1 p.2 + lengths t

noncomputable def gaps (x : X) (t : List (X × X)) (y : X) : ℝ :=
  match t with
  | [] => dist x y
  | p :: s => dist x p.1 + gaps p.2 s y

def costs (A : Set (X × X)) (c : ℝ) (x y : X) : Set ℝ :=
  {w | ∃ t : List (X × X), (∀ p ∈ t, p ∈ A) ∧ w = gaps x t y - c * lengths t}

def NoNeg (A : Set (X × X)) (c : ℝ) : Prop :=
  ∀ x w, w ∈ costs A c x x → 0 ≤ w

def Sep (A : Set (X × X)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    5 * max (dist p.1 p.2) (dist q.1 q.2) ≤ dist p.2 q.1

def Quarter (C F : Set (X × X)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ F, 4 * dist q.1 q.2 ≤ dist p.1 p.2

def spaced (p : X × X) : List (X × X) → Prop
  | [] => True
  | q :: t =>
    5 * max (dist p.1 p.2) (dist q.1 q.2) ≤ dist p.2 q.1 ∧ spaced q t

theorem gaps_nonneg (x y : X) (t : List (X × X)) : 0 ≤ gaps x t y := by
  induction t generalizing x with
  | nil => exact dist_nonneg
  | cons p t ih => exact add_nonneg dist_nonneg (ih p.2)

theorem chord (x y : X) (t : List (X × X)) :
    dist x y ≤ gaps x t y + lengths t := by
  induction t generalizing x with
  | nil => simp [gaps, lengths]
  | cons p t ih =>
    have h := ih p.2
    have h₁ := dist_triangle x p.1 y
    have h₂ := dist_triangle p.1 p.2 y
    simp only [gaps, lengths]
    linarith

theorem charge_tail (p : X × X) (t : List (X × X)) (y : X) (h : spaced p t) :
    5 * lengths t ≤ gaps p.2 t y := by
  induction t generalizing p with
  | nil => simpa [lengths, gaps] using (dist_nonneg : 0 ≤ dist p.2 y)
  | cons q t ih =>
    obtain ⟨hs, ht⟩ := h
    have hr := ih q ht
    have hq := le_max_right (dist p.1 p.2) (dist q.1 q.2)
    simp only [lengths, gaps]
    linarith

theorem fine_block (x y : X) (B : ℝ) (p : X × X) (t : List (X × X))
    (hB : B ≤ dist x y) (hf : 4 * dist p.1 p.2 ≤ B) (hs : spaced p t) :
    5 * (B + lengths (p :: t)) ≤ 9 * gaps x (p :: t) y := by
  have hc := chord x y (p :: t)
  cases t with
  | nil =>
    simp only [lengths, add_zero] at hc ⊢
    linarith [show 0 ≤ dist p.1 p.2 from dist_nonneg]
  | cons q s =>
    have ht := charge_tail p (q :: s) y hs
    have hfirst := hs.1
    have hp := le_max_left (dist p.1 p.2) (dist q.1 q.2)
    have htail := gaps_nonneg q.2 y s
    have hstart : 0 ≤ dist x p.1 := dist_nonneg
    simp only [lengths, gaps] at hc ht ⊢
    linarith

noncomputable def link (p q : X × X) : ℝ :=
  dist p.2 q.1 - (5/9) * dist p.1 p.2

noncomputable def chain (p : X × X) (t : List (X × X)) (q : X × X) : ℝ :=
  match t with
  | [] => link p q
  | r :: u => link p r + chain r u q

theorem chain_eq (p q : X × X) (t : List (X × X)) :
    chain p t q = gaps p.2 t q.1 - (5/9) * (dist p.1 p.2 + lengths t) := by
  induction t generalizing p with
  | nil => simp [chain, link, gaps, lengths]
  | cons r t ih =>
    simp only [chain, link, gaps, lengths, ih]
    ring

theorem chain_append (p r q : X × X) (s u : List (X × X)) :
    chain p (s ++ r :: u) q = chain p s r + chain r u q := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => simp [chain, ih, add_assoc]

theorem same_gap {A : Set (X × X)} (hA : Sep A) {p q : X × X}
    (hp : p ∈ A) (hq : q ∈ A) : dist p.1 p.2 ≤ dist p.2 q.1 := by
  by_cases e : p = q
  · subst q
    exact (dist_comm _ _).le
  · have H := hA p hp q hq e
    have M := le_max_left (dist p.1 p.2) (dist q.1 q.2)
    linarith [show 0 ≤ dist p.1 p.2 from dist_nonneg]

theorem link_good {A : Set (X × X)} (hA : Sep A) {p q : X × X}
    (hp : p ∈ A) (hq : q ∈ A) : 0 ≤ link p q := by
  have H := same_gap hA hp hq
  unfold link
  linarith [show 0 ≤ dist p.1 p.2 from dist_nonneg]

theorem thin {F : Set (X × X)} (hF : Sep F) (z : X × X) (t : List (X × X)) :
    ∀ p ∈ F, (∀ a ∈ t, a ∈ F) →
      ∃ s, spaced p s ∧ chain p s z ≤ chain p t z := by
  induction t with
  | nil =>
    intro p hp ht
    exact ⟨[], trivial, le_rfl⟩
  | cons r t ih =>
    intro p hp ht
    have hr := ht r (by simp)
    obtain ⟨s, hs, H⟩ := ih r hr (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    by_cases e : p = r
    · subst p
      exact ⟨s, hs, H.trans (le_add_of_nonneg_left (link_good hF hr hr))⟩
    · exact ⟨r :: s, ⟨hF p hp r hr e, hs⟩, add_le_add_left H (link p r)⟩

theorem block_cost {C F : Set (X × X)} (hC : Sep C) (hF : Sep F) (hQ : Quarter C F)
    {p q : X × X} (hp : p ∈ C) (hq : q ∈ C) (t : List (X × X))
    (ht : ∀ a ∈ t, a ∈ F) : 0 ≤ chain p t q := by
  cases t with
  | nil => exact link_good hC hp hq
  | cons r t =>
    have hr := ht r (by simp)
    obtain ⟨s, hs, H⟩ := thin hF q t r hr (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    have HB := fine_block p.2 q.1 (dist p.1 p.2) r s (same_gap hC hp hq) (hQ p hp r hr) hs
    have H₀ : 0 ≤ chain p (r :: s) q := by rw [chain_eq]; linarith
    exact H₀.trans (add_le_add_left H (link p r))

theorem split_at_mem {α : Type*} {r : α} {t : List α} (hr : r ∈ t) :
    ∃ s u, t = s ++ r :: u := by
  induction t with
  | nil => simp at hr
  | cons a t ih =>
    rcases List.mem_cons.mp hr with e | h
    · subst a
      exact ⟨[], t, rfl⟩
    · obtain ⟨s, u, hs⟩ := ih h
      exact ⟨a :: s, u, congrArg (a :: ·) hs⟩

theorem coarse_chain {C F : Set (X × X)} (hC : Sep C) (hF : Sep F) (hQ : Quarter C F)
    (n : ℕ) : ∀ (t : List (X × X)), t.length = n → ∀ p ∈ C, ∀ q ∈ C,
      (∀ a ∈ t, a ∈ C ∪ F) → 0 ≤ chain p t q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hlen p hp q hq ht
    by_cases H : ∃ r ∈ t, r ∈ C
    · obtain ⟨r, hr, hrc⟩ := H
      obtain ⟨s, u, rfl⟩ := split_at_mem hr
      simp only [List.length_append, List.length_cons] at hlen
      rw [chain_append]
      apply add_nonneg
      · exact ih s.length (by omega) s rfl p hp r hrc
          (fun a ha => ht a (List.mem_append.mpr (.inl ha)))
      · exact ih u.length (by omega) u rfl r hrc q hq
          (fun a ha => ht a (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ ha))))
    · apply block_cost hC hF hQ hp hq t
      intro a ha
      rcases ht a ha with hc | hf
      · exact (H ⟨a, ha, hc⟩).elim
      · exact hf

theorem fine_chain {F : Set (X × X)} (hF : Sep F) (q : X × X) (hq : q ∈ F)
    (t : List (X × X)) : ∀ p ∈ F, (∀ a ∈ t, a ∈ F) → 0 ≤ chain p t q := by
  induction t with
  | nil => exact fun p hp _ => link_good hF hp hq
  | cons r t ih =>
    intro p hp ht
    have hr := ht r (by simp)
    exact add_nonneg (link_good hF hp hr)
      (ih r hr (fun a ha => ht a (List.mem_cons_of_mem _ ha)))

theorem closed_chain {C F : Set (X × X)} (hC : Sep C) (hF : Sep F) (hQ : Quarter C F)
    (p : X × X) (hp : p ∈ C ∪ F) (t : List (X × X)) (ht : ∀ a ∈ t, a ∈ C ∪ F) :
    0 ≤ chain p t p := by
  by_cases hpc : p ∈ C
  · exact coarse_chain hC hF hQ _ t rfl p hpc p hpc ht
  by_cases H : ∃ r ∈ t, r ∈ C
  · obtain ⟨r, hr, hrc⟩ := H
    obtain ⟨s, u, rfl⟩ := split_at_mem hr
    have ht' : ∀ a ∈ u ++ p :: s, a ∈ C ∪ F := by
      intro a ha
      rcases List.mem_append.mp ha with hu | hs
      · exact ht a (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hu)))
      · rcases List.mem_cons.mp hs with rfl | hs
        · exact hp
        · exact ht a (List.mem_append.mpr (.inl hs))
    have H' := coarse_chain hC hF hQ _ (u ++ p :: s) rfl r hrc r hrc ht'
    rw [chain_append] at H' ⊢
    linarith only [H']
  · have hpf : p ∈ F := (show p ∈ C ∨ p ∈ F from hp).resolve_left hpc
    apply fine_chain hF p hpf t p hpf
    intro a ha
    rcases ht a ha with hc | hf
    · exact (H ⟨a, ha, hc⟩).elim
    · exact hf

theorem gaps_end (s y z : X) (t : List (X × X)) :
    gaps s t z ≤ gaps s t y + dist y z := by
  induction t generalizing s with
  | nil => exact dist_triangle s y z
  | cons p t ih =>
    simp only [gaps]
    linarith [ih p.2]

theorem two_generation_noNeg {C F : Set (X × X)} (hC : Sep C) (hF : Sep F)
    (hQ : Quarter C F) {c : ℝ} (hc : c ≤ 5/9) : NoNeg (C ∪ F) c := by
  rintro x w ⟨t, ht, rfl⟩
  have hn : 0 ≤ lengths t := by
    clear ht
    induction t with
    | nil => exact le_rfl
    | cons a s ih => exact add_nonneg dist_nonneg ih
  have hm := mul_le_mul_of_nonneg_right hc hn
  cases t with
  | nil => simp [lengths, gaps]
  | cons p t =>
    have H := closed_chain hC hF hQ p (ht p (by simp)) t
      (fun a ha => ht a (List.mem_cons_of_mem _ ha))
    rw [chain_eq] at H
    have E := gaps_end p.2 x p.1 t
    simp only [gaps, lengths] at hm ⊢
    linarith

theorem sharp_cycle (c : ℝ) :
    gaps (7 : ℝ) [(7,0), (0,1), (6,7)] 7 -
      c * lengths (X := ℝ) [(7,0), (0,1), (6,7)] = 5 - 9*c := by
  norm_num [gaps, lengths, Real.dist_eq] <;> ring

end DemandTest
```
