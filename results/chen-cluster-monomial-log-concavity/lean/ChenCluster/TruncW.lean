import ChenCluster.Disproof

/-!
# A faster exact truncation: sorted merging and linear-functional bounds

`truncFrom` computes f^k level by level, like `truncPow`, but merges like terms by a linear merge of
sorted lists (`mergeAdd`; its coefficient lemma holds whether or not the lists are sorted, so
sorting matters only for speed) and keeps only exponents a with lo ≤ ⟨w, a⟩ ≤ hi for a list of
linear functionals w. It can start from a stored list for an intermediate level, so a long
computation can be checked in stages. `truncFrom_spec`: the coefficients are exact wherever the top
level's bounds hold.
-/

namespace ChenCluster

/-- Lexicographic comparison of exponents. -/
def cmpE : Exp → Exp → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else cmpE as bs

theorem cmpE_eq : ∀ a b : Exp, cmpE a b = .eq → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [cmpE] at h
  | _ :: _, [], h => by simp [cmpE] at h
  | a :: as, b :: bs, h => by
    simp only [cmpE] at h
    split_ifs at h with h1 h2
    have hab : a = b := by omega
    rw [hab, cmpE_eq as bs h]

/-- Merge two lists, adding the coefficients of equal exponents (with fuel; on running out of fuel
the lists are concatenated, which keeps every coefficient). -/
def mergeAdd : ℕ → LP → LP → LP
  | 0, l1, l2 => l1 ++ l2
  | _ + 1, [], l2 => l2
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys =>
    match cmpE x.1 y.1 with
    | .lt => x :: mergeAdd f xs (y :: ys)
    | .gt => y :: mergeAdd f (x :: xs) ys
    | .eq => (x.1, x.2 + y.2) :: mergeAdd f xs ys

theorem coeffOf_mergeAdd : ∀ (fuel : ℕ) (l1 l2 : LP) (a : Exp),
    coeffOf (mergeAdd fuel l1 l2) a = coeffOf l1 a + coeffOf l2 a
  | 0, l1, l2, a => coeffOf_append l1 l2 a
  | _ + 1, [], l2, a => by simp [mergeAdd, coeffOf_nil]
  | _ + 1, x :: xs, [], a => by simp [mergeAdd, coeffOf_nil]
  | f + 1, x :: xs, y :: ys, a => by
    simp only [mergeAdd]
    split
    · simp only [coeffOf_cons, coeffOf_mergeAdd f xs (y :: ys) a]
      ring
    · simp only [coeffOf_cons, coeffOf_mergeAdd f (x :: xs) ys a]
      ring
    · rename_i h
      have hxy := cmpE_eq _ _ h
      simp only [coeffOf_cons, coeffOf_mergeAdd f xs ys a, hxy]
      split_ifs <;> ring

theorem WF_mergeAdd : ∀ (fuel : ℕ) (l1 l2 : LP), WF l1 → WF l2 → WF (mergeAdd fuel l1 l2)
  | 0, l1, l2, h1, h2 => fun z hz => by
    rcases List.mem_append.mp hz with h | h
    · exact h1 z h
    · exact h2 z h
  | _ + 1, [], l2, _, h2 => by simpa [mergeAdd] using h2
  | _ + 1, x :: xs, [], h1, _ => by simpa [mergeAdd] using h1
  | f + 1, x :: xs, y :: ys, h1, h2 => by
    have h1' : WF xs := fun z hz => h1 z (List.mem_cons_of_mem _ hz)
    have h2' : WF ys := fun z hz => h2 z (List.mem_cons_of_mem _ hz)
    simp only [mergeAdd]
    split
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1 _ List.mem_cons_self
      · exact WF_mergeAdd f xs (y :: ys) h1' h2 z hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h2 _ List.mem_cons_self
      · exact WF_mergeAdd f (x :: xs) ys h1 h2' z hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h1 x List.mem_cons_self
      · exact WF_mergeAdd f xs ys h1' h2' z hz

/-- f · P, merging as it goes. -/
def mulMerge (f P : LP) : LP :=
  f.foldl (fun acc y => mergeAdd 100000 acc (P.map (fun x => (addE y.1 x.1, y.2 * x.2)))) []

theorem coeffOf_mulMerge_aux (P : LP) (a : Exp) : ∀ (f acc : LP),
    coeffOf (f.foldl (fun acc y => mergeAdd 100000 acc (P.map (fun x => (addE y.1 x.1, y.2 * x.2)))) acc) a
      = coeffOf acc a + coeffOf (mulLP f P) a
  | [], acc => by simp [mulLP, coeffOf_nil]
  | y :: f, acc => by
    rw [List.foldl_cons, coeffOf_mulMerge_aux P a f, coeffOf_mergeAdd]
    have : mulLP (y :: f) P = P.map (fun x => (addE y.1 x.1, y.2 * x.2)) ++ mulLP f P := by
      simp [mulLP, List.flatMap_cons]
    rw [this, coeffOf_append]
    ring

theorem coeffOf_mulMerge (f P : LP) (a : Exp) : coeffOf (mulMerge f P) a = coeffOf (mulLP f P) a := by
  unfold mulMerge
  rw [coeffOf_mulMerge_aux, coeffOf_nil, zero_add]

theorem WF_mulMerge (f P : LP) : WF (mulMerge f P) := by
  have : ∀ (f acc : LP), WF acc →
      WF (f.foldl (fun acc y => mergeAdd 100000 acc (P.map (fun x => (addE y.1 x.1, y.2 * x.2)))) acc) := by
    intro f
    induction f with
    | nil => intro acc h; exact h
    | cons y f ih =>
      intro acc h
      rw [List.foldl_cons]
      apply ih
      apply WF_mergeAdd _ _ _ h
      intro z hz
      simp only [List.mem_map] at hz
      obtain ⟨x, _, rfl⟩ := hz
      exact length_addE _ _
  exact this f [] (fun _ h => by simp at h)

/-- ⟨w, a⟩. -/
def dotL : Exp → Exp → ℤ
  | w :: ws, a :: as => w * a + dotL ws as
  | _, _ => 0

theorem dotL_eq_sum : ∀ (w a : Exp), dotL w a = ∑ i ∈ Finset.range w.length, w.getD i 0 * a.getD i 0
  | [], _ => by simp [dotL]
  | w :: ws, [] => by simp [dotL]
  | w :: ws, a :: as => by
    rw [dotL, dotL_eq_sum ws as, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem dotL_subE (w a y : Exp) (hw : w.length ≤ 7) :
    dotL w (subE a y) = dotL w a - dotL w y := by
  rw [dotL_eq_sum, dotL_eq_sum, dotL_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  rw [getD_subE _ _ i (by omega)]
  ring

/-- lo_t ≤ ⟨w_t, a⟩ ≤ hi_t for every functional w_t (lists read in parallel). -/
def kp : List Exp → List ℤ → List ℤ → Exp → Bool
  | w :: W, l :: L, h :: H, a => decide (l ≤ dotL w a ∧ dotL w a ≤ h) && kp W L H a
  | _, _, _, _ => true

/-- Compatibility of two consecutive levels with f: lo ≤ lo' − ⟨w, y⟩ and hi' − ⟨w, y⟩ ≤ hi. -/
def propOK : List Exp → List ℤ → List ℤ → List ℤ → List ℤ → LP → Bool
  | [], _, _, _, _, _ => true
  | w :: W, l :: L, h :: H, l' :: L', h' :: H', f =>
    decide (w.length ≤ 7) &&
      f.all (fun y => decide (l ≤ l' - dotL w y.1 ∧ h' - dotL w y.1 ≤ h)) && propOK W L H L' H' f
  | _ :: _, _, _, _, _, _ => false

theorem kp_prop : ∀ (W : List Exp) (L H L' H' : List ℤ) (f : LP) (a : Exp) (y : Exp × ℤ),
    propOK W L H L' H' f = true → kp W L' H' a = true → y ∈ f → kp W L H (subE a y.1) = true
  | [], _, _, _, _, _, _, _, _, _, _ => by simp [kp]
  | w :: W, l :: L, h :: H, l' :: L', h' :: H', f, a, y, hp, hk, hy => by
    simp only [propOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
    simp only [kp, Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
    obtain ⟨⟨hw, hf⟩, hrest⟩ := hp
    refine ⟨?_, kp_prop W L H L' H' f a y hrest hk.2 hy⟩
    rw [dotL_subE _ _ _ hw]
    have := hf y hy
    omega
  | w :: W, [], _, _, _, _, _, _, hp, _, _ => by simp [propOK] at hp
  | w :: W, _ :: _, [], _, _, _, _, _, hp, _, _ => by simp [propOK] at hp
  | w :: W, _ :: _, _ :: _, [], _, _, _, _, hp, _, _ => by simp [propOK] at hp
  | w :: W, _ :: _, _ :: _, _ :: _, [], _, _, _, hp, _, _ => by simp [propOK] at hp

/-- Continue a truncated power from a list R (standing for level m): each further level multiplies
by f, merges, and keeps the exponents within that level's bounds. The bounds are listed from the top
level down: `bs = [(lo_{m+r}, hi_{m+r}), …, (lo_{m+1}, hi_{m+1})]`. -/
def truncFrom (f : LP) (W : List Exp) (R : LP) : List (List ℤ × List ℤ) → LP
  | [] => R
  | b :: bs => (mulMerge f (truncFrom f W R bs)).filter (fun x => kp W b.1 b.2 x.1)

theorem WF_truncFrom (f : LP) (W : List Exp) (R : LP) (hR : WF R) : ∀ bs, WF (truncFrom f W R bs)
  | [] => hR
  | _ :: _ => WF_filter (WF_mulMerge _ _) _

/-- Each level is compatible with the one below it. -/
def propChain (f : LP) (W : List Exp) : List (List ℤ × List ℤ) → Bool
  | b :: c :: rest => propOK W c.1 c.2 b.1 b.2 f && propChain f W (c :: rest)
  | _ => true

/-- Exactness is carried from the base list R (exact at level m within the bounds b₀) to the top. -/
theorem truncFrom_spec (f : LP) (W : List Exp) (R : LP) (hR : WF R) (m : ℕ) (b₀ : List ℤ × List ℤ)
    (hbase : ∀ a : Exp, a.length = 7 → kp W b₀.1 b₀.2 a = true → coeffOf R a = coeffOf (powLP f m) a) :
    ∀ (bs : List (List ℤ × List ℤ)), propChain f W (bs ++ [b₀]) = true →
      ∀ a : Exp, a.length = 7 → kp W ((bs ++ [b₀]).headD b₀).1 ((bs ++ [b₀]).headD b₀).2 a = true →
        coeffOf (truncFrom f W R bs) a = coeffOf (powLP f (m + bs.length)) a
  | [], _, a, ha, hk => by
    simp only [truncFrom, List.length_nil, Nat.add_zero]
    exact hbase a ha (by simpa using hk)
  | b :: bs, hc, a, ha, hk => by
    simp only [truncFrom, List.length_cons, ← add_assoc, powLP]
    simp only [List.cons_append, List.headD_cons] at hk
    rw [coeffOf_filter, if_pos hk, coeffOf_mulMerge,
      coeffOf_mulLP _ _ _ (WF_truncFrom f W R hR bs) ha,
      coeffOf_mulLP _ _ _ (WF_powLP f _) ha]
    refine congrArg List.sum (List.map_congr_left (fun y hy => ?_))
    congr 1
    have hsplit : ∃ c rest, bs ++ [b₀] = c :: rest := by
      cases bs with
      | nil => exact ⟨b₀, [], rfl⟩
      | cons c rest => exact ⟨c, rest ++ [b₀], rfl⟩
    obtain ⟨c, rest, hcr⟩ := hsplit
    rw [List.cons_append, hcr] at hc
    simp only [propChain, Bool.and_eq_true] at hc
    apply truncFrom_spec f W R hR m b₀ hbase bs (by rw [hcr]; exact hc.2) _ (length_subE _ _)
    rw [hcr, List.headD_cons]
    exact kp_prop W c.1 c.2 b.1 b.2 f a y hc.1 hk hy

end ChenCluster
