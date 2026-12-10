import Mathlib

/-!
# Core graph lemma behind Question 9.4 of Benedetti and Menara (arXiv:2611.08071v1)

A graph is given by a relation `adj` on a type `V` and a predicate `Vx` singling out its vertices.
A *clique* is a finite set of vertices that are pairwise adjacent, `Nb K` is the common
neighbourhood of `K` (inside the vertex set), a *bag* is a clique with at least `d` vertices.

`core`: if `adj` is symmetric and irreflexive and, for every clique `K` with `|K| + 2 ≤ d`, the
common neighbourhood of `K` carries a level function towards any nonempty target (which holds when
it induces a connected graph, `lv_of_conn`), then any two `d`-cliques `A`, `B` are joined by a
sequence of `d`-cliques, each obtained from the previous one by exchanging one vertex, in which no
removed vertex ever returns (`FW`).
-/

namespace SubflagHirsch

/-- A clique: a finite set of vertices, pairwise adjacent. -/
def IsClq {V : Type*} (adj : V → V → Prop) (Vx : V → Prop) (C : Finset V) : Prop :=
  (∀ v ∈ C, Vx v) ∧ ∀ u ∈ C, ∀ v ∈ C, u ≠ v → adj u v

/-- The common neighbourhood of `K`: vertices adjacent to every element of `K`. -/
def Nb {V : Type*} (adj : V → V → Prop) (Vx : V → Prop) (K : Finset V) (v : V) : Prop :=
  Vx v ∧ ∀ u ∈ K, adj u v

/-- A bag: a clique with at least `d` vertices. -/
def IsBag {V : Type*} (adj : V → V → Prop) (Vx : V → Prop) (d : ℕ) (C : Finset V) : Prop :=
  IsClq adj Vx C ∧ d ≤ C.card

/-- Bag paths from `C`: `BP C C' T` is a sequence of bags from `C` to `C'` whose union is `T`,
consecutive bags sharing at least `d - 1` vertices, in which every vertex occupies an interval
(a vertex of a new bag that was seen before lies in the previous bag). -/
inductive BP {V : Type*} [DecidableEq V] (adj : V → V → Prop) (Vx : V → Prop) (d : ℕ)
    (C : Finset V) : Finset V → Finset V → Prop
  | refl : IsBag adj Vx d C → BP adj Vx d C C C
  | snoc {C' T : Finset V} (C'' : Finset V) : BP adj Vx d C C' T → IsBag adj Vx d C'' →
      d ≤ (C' ∩ C'').card + 1 → (∀ v ∈ T, v ∈ C'' → v ∈ C') → BP adj Vx d C C'' (T ∪ C'')

/-- Facet walks from `F`: `FW F F' X m` is a sequence of `m` single-vertex exchanges leading from
`F` to `F'` through cliques, `X` is the set of removed vertices, and no added vertex was removed
before. -/
inductive FW {V : Type*} [DecidableEq V] (adj : V → V → Prop) (Vx : V → Prop)
    (F : Finset V) : Finset V → Finset V → ℕ → Prop
  | refl : FW adj Vx F F ∅ 0
  | step {F' X : Finset V} {m : ℕ} (v u : V) : FW adj Vx F F' X m → v ∈ F' → u ∉ F' → u ∉ X →
      IsClq adj Vx (insert u (F'.erase v)) →
      FW adj Vx F (insert u (F'.erase v)) (insert v X) (m + 1)

/-- The first-reach statement in the context `K`: from any bag containing `K` one can reach any
nonempty target `S` inside the common neighbourhood of `K`, at a vertex `y`, keeping `K` in every
bag, such that every touched vertex of `S` and every touched neighbour of `y` is in the last bag. -/
def PStmt {V : Type*} [DecidableEq V] (adj : V → V → Prop) (Vx : V → Prop) (d : ℕ)
    (K : Finset V) : Prop :=
  ∀ C : Finset V, IsBag adj Vx d C → K ⊆ C → ∀ S : V → Prop, (∀ v, S v → Nb adj Vx K v) →
    (∃ v, S v) →
    ∃ (C' T : Finset V) (y : V), BP adj Vx d C C' T ∧ K ⊆ C' ∧ (∀ v ∈ T, v ∈ K ∨ Nb adj Vx K v) ∧
      y ∈ C' ∧ S y ∧ (∀ v ∈ T, S v → v ∈ C') ∧ (∀ v ∈ T, adj v y → v ∈ C')

/-- Level hypothesis: for every clique `K` with `|K| + 2 ≤ d` and every nonempty target `S` in its
common neighbourhood there is a level function: zero exactly on `S`, every positive level has a
neighbour one level down, adjacent levels differ by at most one. -/
def LvHyp {V : Type*} (adj : V → V → Prop) (Vx : V → Prop) (d : ℕ) : Prop :=
  ∀ K : Finset V, IsClq adj Vx K → K.card + 2 ≤ d → ∀ S : V → Prop, (∀ v, S v → Nb adj Vx K v) →
    (∃ v, S v) →
    ∃ ℓ : V → ℕ, (∀ v, Nb adj Vx K v → (ℓ v = 0 ↔ S v)) ∧
      (∀ v, Nb adj Vx K v → ∀ k, ℓ v = k + 1 → ∃ u, Nb adj Vx K u ∧ adj v u ∧ ℓ u = k) ∧
      (∀ u v, Nb adj Vx K u → Nb adj Vx K v → adj u v → ℓ u ≤ ℓ v + 1)

/-- `RT N b a`: `a` reaches `b` by a path all of whose vertices satisfy `N`. -/
inductive RT {V : Type*} (adj : V → V → Prop) (N : V → Prop) (b : V) : V → Prop
  | refl : RT adj N b b
  | head {a c : V} : N a → N c → adj a c → RT adj N b c → RT adj N b a

/-- Connectivity hypothesis: for every clique `K` with `|K| + 2 ≤ d`, the common neighbourhood of
`K` induces a connected graph. -/
def ConnHyp {V : Type*} (adj : V → V → Prop) (Vx : V → Prop) (d : ℕ) : Prop :=
  ∀ K : Finset V, IsClq adj Vx K → K.card + 2 ≤ d → ∀ u v, Nb adj Vx K u → Nb adj Vx K v →
    RT adj (Nb adj Vx K) v u

/-- `Rk N S m v`: there is a path of exactly `m` steps from `v` into `S`, all later vertices
in `N`. -/
def Rk {V : Type*} (adj : V → V → Prop) (N : V → Prop) (S : V → Prop) : ℕ → V → Prop
  | 0 => fun v => S v
  | m + 1 => fun v => ∃ u, N u ∧ adj v u ∧ Rk adj N S m u

section Lemmas

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} {Vx : V → Prop} {d : ℕ}

theorem card_ins {s : Finset V} {a : V} (h : a ∉ s) : (insert a s).card = s.card + 1 := by
  exact Finset.card_insert_of_notMem h

theorem card_swap {F : Finset V} {v u : V} (hv : v ∈ F) (hu : u ∉ F) :
    (insert u (F.erase v)).card = F.card := by
  have h1 : u ∉ F.erase v := fun h => hu (Finset.mem_of_mem_erase h)
  have h2 : (F.erase v).card = F.card - 1 := Finset.card_erase_of_mem hv
  have h3 : 0 < F.card := Finset.card_pos.mpr ⟨v, hv⟩
  rw [card_ins h1]
  omega

theorem ins_sub {s t : Finset V} {a : V} (ha : a ∈ t) (hst : s ⊆ t) : insert a s ⊆ t := by
  intro u hu
  rcases Finset.mem_insert.mp hu with h | h
  · rw [h]; exact ha
  · exact hst h

theorem exists_filter (C : Finset V) (p : V → Prop) :
    ∃ D : Finset V, ∀ u, u ∈ D ↔ (u ∈ C ∧ p u) := by
  classical
  exact ⟨C.filter p, fun u => Finset.mem_filter⟩

theorem clq_subset {C F : Finset V} (hC : IsClq adj Vx C) (h : F ⊆ C) : IsClq adj Vx F :=
  ⟨fun v hv => hC.1 v (h hv), fun u hu v hv huv => hC.2 u (h hu) v (h hv) huv⟩

theorem clq_mem_or_nb {C K : Finset V} (hC : IsClq adj Vx C) (hK : K ⊆ C) :
    ∀ v ∈ C, v ∈ K ∨ Nb adj Vx K v := by
  intro v hv
  by_cases h : v ∈ K
  · exact Or.inl h
  · refine Or.inr ⟨hC.1 v hv, fun u hu => ?_⟩
    exact hC.2 u (hK hu) v hv (fun e => h (by rw [← e]; exact hu))

theorem nb_insert_iff {K : Finset V} {x v : V} :
    Nb adj Vx (insert x K) v ↔ adj x v ∧ Nb adj Vx K v := by
  constructor
  · intro h
    exact ⟨h.2 x (Finset.mem_insert_self x K), h.1,
      fun u hu => h.2 u (Finset.mem_insert_of_mem hu)⟩
  · intro h
    refine ⟨h.2.1, fun u hu => ?_⟩
    rcases Finset.mem_insert.mp hu with e | e
    · rw [e]; exact h.1
    · exact h.2.2 u e

theorem nb_not_mem (hi : ∀ u, ¬ adj u u) {K : Finset V} {v : V} (h : Nb adj Vx K v) : v ∉ K :=
  fun hv => hi v (h.2 v hv)

theorem clq_insert (hs : ∀ u v, adj u v → adj v u) {K : Finset V} {x : V}
    (hK : IsClq adj Vx K) (hx : Nb adj Vx K x) : IsClq adj Vx (insert x K) := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with h | h
    · rw [h]; exact hx.1
    · exact hK.1 v h
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with hu | hu
    · rcases Finset.mem_insert.mp hv with hv | hv
      · exact absurd (hu.trans hv.symm) huv
      · rw [hu]; exact hs v x (hx.2 v hv)
    · rcases Finset.mem_insert.mp hv with hv | hv
      · rw [hv]; exact hx.2 u hu
      · exact hK.2 u hu v hv huv

/-! ### Bag paths -/

theorem BP.bag_start {C C' T : Finset V} (h : BP adj Vx d C C' T) : IsBag adj Vx d C := by
  induction h with
  | refl hb => exact hb
  | snoc C'' hbp hb ho hj ih => exact ih

theorem BP.bag_end {C C' T : Finset V} (h : BP adj Vx d C C' T) : IsBag adj Vx d C' := by
  cases h with
  | refl hb => exact hb
  | snoc C'' hbp hb ho hj => exact hb

theorem BP.start_sub {C C' T : Finset V} (h : BP adj Vx d C C' T) : C ⊆ T := by
  induction h with
  | refl hb => exact fun v hv => hv
  | snoc C'' hbp hb ho hj ih => exact fun v hv => Finset.mem_union_left _ (ih hv)

theorem BP.end_sub {C C' T : Finset V} (h : BP adj Vx d C C' T) : C' ⊆ T := by
  cases h with
  | refl hb => exact fun v hv => hv
  | snoc C'' hbp hb ho hj => exact fun v hv => Finset.mem_union_right _ hv

/-- Concatenation: a vertex touched by both parts must lie in the junction bag. -/
theorem BP.comp {C C₁ C₂ T₁ T₂ : Finset V} (h₁ : BP adj Vx d C C₁ T₁)
    (h₂ : BP adj Vx d C₁ C₂ T₂) (hj : ∀ v ∈ T₁, v ∈ T₂ → v ∈ C₁) :
    BP adj Vx d C C₂ (T₁ ∪ T₂) := by
  induction h₂ with
  | refl hb =>
    have he : T₁ ∪ C₁ = T₁ := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_union.mp hv with hv | hv
        · exact hv
        · exact h₁.end_sub hv
      · intro hv
        exact Finset.mem_union_left _ hv
    rw [he]
    exact h₁
  | snoc C'' hbp hb ho hjj ih =>
    have ih' := ih (fun v hv hv' => hj v hv (Finset.mem_union_left _ hv'))
    have h3 := BP.snoc C'' ih' hb ho (by
      intro v hv hv''
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hjj v (hbp.start_sub (hj v hv (Finset.mem_union_right _ hv''))) hv''
      · exact hjj v hv hv'')
    rw [Finset.union_assoc] at h3
    exact h3

/-! ### Facet walks -/

theorem FW.clq {F F' X : Finset V} {m : ℕ} (h : FW adj Vx F F' X m) (hF : IsClq adj Vx F) :
    IsClq adj Vx F' := by
  cases h with
  | refl => exact hF
  | step v u hfw hv hu huX hc => exact hc

theorem FW.card_eq {F F' X : Finset V} {m : ℕ} (h : FW adj Vx F F' X m) : F'.card = F.card := by
  induction h with
  | refl => rfl
  | step v u hfw hv hu huX hc ih => rw [card_swap hv hu]; exact ih

/-- A removed vertex is not in the current facet. -/
theorem FW.disj {F F' X : Finset V} {m : ℕ} (h : FW adj Vx F F' X m) : ∀ w ∈ X, w ∉ F' := by
  induction h with
  | refl => intro w hw; simp at hw
  | step v u hfw hv hu huX hc ih =>
    intro w hw hw'
    rcases Finset.mem_insert.mp hw with hw | hw
    · rw [hw] at hw'
      rcases Finset.mem_insert.mp hw' with h | h
      · exact hu (by rw [← h]; exact hv)
      · exact (Finset.mem_erase.mp h).1 rfl
    · rcases Finset.mem_insert.mp hw' with h | h
      · exact huX (by rw [← h]; exact hw)
      · exact ih w hw (Finset.mem_erase.mp h).2

/-- The number of exchanges is the number of removed vertices. -/
theorem FW.card_X {F F' X : Finset V} {m : ℕ} (h : FW adj Vx F F' X m) : X.card = m := by
  induction h with
  | refl => simp
  | step v u hfw hv hu huX hc ih =>
    rw [card_ins (fun hvX => hfw.disj v hvX hv), ih]

theorem FW.vx {F F' X : Finset V} {m : ℕ} (h : FW adj Vx F F' X m) (hF : IsClq adj Vx F) :
    ∀ w ∈ X, Vx w := by
  induction h with
  | refl => intro w hw; simp at hw
  | step v u hfw hv hu huX hc ih =>
    intro w hw
    rcases Finset.mem_insert.mp hw with hw | hw
    · rw [hw]; exact (hfw.clq hF).1 v hv
    · exact ih w hw

/-- One bag transition `C' → C''`: a facet inside `C'` is moved into `C''` by exchanges that remove
only vertices outside `C''` and add only vertices of `C''`. -/
theorem trans_step {C' C'' : Finset V} (hC' : IsClq adj Vx C') (hC'' : IsBag adj Vx d C'')
    (ho : d ≤ (C' ∩ C'').card + 1) {F₀ : Finset V} :
    ∀ k : ℕ, ∀ (F X : Finset V) (m : ℕ), FW adj Vx F₀ F X m → F ⊆ C' → F.card = d →
      (F \ C'').card ≤ k → (∀ w ∈ X, w ∉ C'') →
      ∃ (F'' X'' : Finset V) (m'' : ℕ), FW adj Vx F₀ F'' X'' m'' ∧ F'' ⊆ C'' ∧ F''.card = d ∧
        (∀ w ∈ X'', w ∉ C'') ∧ (∀ w ∈ X'', w ∈ X ∨ w ∈ C') := by
  intro k
  induction k with
  | zero =>
    intro F X m hfw hFC hFd hk hX
    have hsub : F ⊆ C'' := by
      intro w hwF
      by_contra hwC
      have h1 : 0 < (F \ C'').card :=
        Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwF, hwC⟩⟩
      omega
    exact ⟨F, X, m, hfw, hsub, hFd, hX, fun w hw => Or.inl hw⟩
  | succ k ih =>
    intro F X m hfw hFC hFd hk hX
    by_cases hsub : F ⊆ C''
    · exact ⟨F, X, m, hfw, hsub, hFd, hX, fun w hw => Or.inl hw⟩
    · obtain ⟨v, hvF, hvC⟩ := Finset.not_subset.mp hsub
      have hpos : 0 < F.card := Finset.card_pos.mpr ⟨v, hvF⟩
      have hX' : ∀ w ∈ insert v X, w ∉ C'' := by
        intro w hw
        rcases Finset.mem_insert.mp hw with h | h
        · rw [h]; exact hvC
        · exact hX w h
      have hce : (F.erase v).card = F.card - 1 := Finset.card_erase_of_mem hvF
      by_cases hu : ∃ u ∈ C' ∩ C'', u ∉ F
      · obtain ⟨u, huI, huF⟩ := hu
        have huC' : u ∈ C' := (Finset.mem_inter.mp huI).1
        have huC'' : u ∈ C'' := (Finset.mem_inter.mp huI).2
        have hsub1 : insert u (F.erase v) ⊆ C' := by
          intro w hw
          rcases Finset.mem_insert.mp hw with h | h
          · rw [h]; exact huC'
          · exact hFC (Finset.mem_of_mem_erase h)
        have hstep := FW.step v u hfw hvF huF (fun h => hX u h huC'') (clq_subset hC' hsub1)
        have hcard1 : (insert u (F.erase v)).card = d := by
          rw [card_swap hvF huF]; exact hFd
        have hk1 : (insert u (F.erase v) \ C'').card ≤ k := by
          have hss : insert u (F.erase v) \ C'' ⊆ (F \ C'').erase v := by
            intro w hw
            have h1 := (Finset.mem_sdiff.mp hw).1
            have h2 := (Finset.mem_sdiff.mp hw).2
            rcases Finset.mem_insert.mp h1 with h | h
            · exact (h2 (by rw [h]; exact huC'')).elim
            · exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,
                Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp h).2, h2⟩⟩
          have h3 := Finset.card_le_card hss
          have h4 : ((F \ C'').erase v).card = (F \ C'').card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hvF, hvC⟩)
          omega
        obtain ⟨F'', X'', m'', hfw'', h1, h2, h3, h4⟩ := ih _ _ _ hstep hsub1 hcard1 hk1 hX'
        refine ⟨F'', X'', m'', hfw'', h1, h2, h3, ?_⟩
        intro w hwX
        rcases h4 w hwX with h | h
        · rcases Finset.mem_insert.mp h with h | h
          · right; rw [h]; exact hFC hvF
          · left; exact h
        · right; exact h
      · have hall : ∀ u ∈ C' ∩ C'', u ∈ F := by
          intro u huI
          by_contra huF
          exact hu ⟨u, huI, huF⟩
        have hI : C' ∩ C'' ⊆ F.erase v := by
          intro w hwI
          exact Finset.mem_erase.mpr
            ⟨fun h => hvC (by rw [← h]; exact (Finset.mem_inter.mp hwI).2), hall w hwI⟩
        have hEq : C' ∩ C'' = F.erase v := Finset.eq_of_subset_of_card_le hI (by omega)
        have hsubE : F.erase v ⊆ C'' := by
          intro w hw
          rw [← hEq] at hw
          exact (Finset.mem_inter.mp hw).2
        obtain ⟨u, huC'', huF⟩ : ∃ u ∈ C'', u ∉ F := by
          by_contra hno
          have hss : C'' ⊆ F.erase v := by
            intro w hwC
            refine Finset.mem_erase.mpr ⟨fun h => hvC (by rw [← h]; exact hwC), ?_⟩
            by_contra hwF
            exact hno ⟨w, hwC, hwF⟩
          have h5 := Finset.card_le_card hss
          have h6 := hC''.2
          omega
        have hsub1 : insert u (F.erase v) ⊆ C'' := by
          intro w hw
          rcases Finset.mem_insert.mp hw with h | h
          · rw [h]; exact huC''
          · exact hsubE h
        have hstep := FW.step v u hfw hvF huF (fun h => hX u h huC'') (clq_subset hC''.1 hsub1)
        have hcard1 : (insert u (F.erase v)).card = d := by
          rw [card_swap hvF huF]; exact hFd
        refine ⟨_, _, _, hstep, hsub1, hcard1, hX', ?_⟩
        intro w hwX
        rcases Finset.mem_insert.mp hwX with h | h
        · right; rw [h]; exact hFC hvF
        · left; exact h

/-- Extraction: along a bag path, a facet inside the first bag is moved into the last bag; removed
vertices were touched and are not in the last bag. -/
theorem extract {C C' T : Finset V} (h : BP adj Vx d C C' T) {F₀ : Finset V} (hF₀ : F₀ ⊆ C)
    (hc : F₀.card = d) :
    ∃ (F' X : Finset V) (m : ℕ), FW adj Vx F₀ F' X m ∧ F' ⊆ C' ∧ F'.card = d ∧
      (∀ w ∈ X, w ∈ T) ∧ (∀ w ∈ X, w ∉ C') := by
  induction h with
  | refl hb =>
    exact ⟨F₀, ∅, 0, FW.refl, hF₀, hc, fun w hw => by simp at hw, fun w hw => by simp at hw⟩
  | snoc C'' hbp hb ho hj ih =>
    obtain ⟨F, X, m, hfw, hFC, hFc, hXT, hXC⟩ := ih
    have hXC'' : ∀ w ∈ X, w ∉ C'' := fun w hw h'' => hXC w hw (hj w (hXT w hw) h'')
    obtain ⟨F'', X'', m'', hfw'', h1, h2, h3, h4⟩ :=
      trans_step hbp.bag_end.1 hb ho ((F \ C'').card) F X m hfw hFC hFc (le_refl _) hXC''
    refine ⟨F'', X'', m'', hfw'', h1, h2, ?_, h3⟩
    intro w hw
    rcases h4 w hw with h | h
    · exact Finset.mem_union_left _ (hXT w h)
    · exact Finset.mem_union_left _ (hbp.end_sub h)

/-! ### First reach -/

/-- Rank one: `|K| = d - 1`. -/
theorem P_one (hs : ∀ u v, adj u v → adj v u) (hi : ∀ u, ¬ adj u u) (K : Finset V)
    (hKd : K.card + 1 = d) : PStmt adj Vx d K := by
  intro C hC hKC S hS hSne
  by_cases hmeet : ∃ v ∈ C, S v
  · obtain ⟨y, hyC, hyS⟩ := hmeet
    exact ⟨C, C, y, BP.refl hC, hKC, clq_mem_or_nb hC.1 hKC, hyC, hyS, fun v hv _ => hv,
      fun v hv _ => hv⟩
  · obtain ⟨y, hyS⟩ := hSne
    have hyK : Nb adj Vx K y := hS y hyS
    obtain ⟨D, hD⟩ := exists_filter C (fun v => adj v y)
    have hKD : K ⊆ D := fun u hu => (hD u).mpr ⟨hKC hu, hyK.2 u hu⟩
    have hyD : y ∉ D := fun h => hi y ((hD y).mp h).2
    have hclq : IsClq adj Vx (insert y D) := by
      refine ⟨?_, ?_⟩
      · intro v hv
        rcases Finset.mem_insert.mp hv with h | h
        · rw [h]; exact hyK.1
        · exact hC.1.1 v ((hD v).mp h).1
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hu | hu
        · rcases Finset.mem_insert.mp hv with hv | hv
          · exact absurd (hu.trans hv.symm) huv
          · rw [hu]; exact hs v y ((hD v).mp hv).2
        · rcases Finset.mem_insert.mp hv with hv | hv
          · rw [hv]; exact ((hD u).mp hu).2
          · exact hC.1.2 u ((hD u).mp hu).1 v ((hD v).mp hv).1 huv
    have hcard : d ≤ (insert y D).card := by
      rw [card_ins hyD]
      have h1 := Finset.card_le_card hKD
      omega
    have hKC' : K ⊆ insert y D := fun u hu => Finset.mem_insert_of_mem (hKD hu)
    have hov : d ≤ (C ∩ insert y D).card + 1 := by
      have h1 : K ⊆ C ∩ insert y D := fun u hu => Finset.mem_inter.mpr ⟨hKC hu, hKC' hu⟩
      have h2 := Finset.card_le_card h1
      omega
    refine ⟨insert y D, C ∪ insert y D, y,
      BP.snoc (insert y D) (BP.refl hC) ⟨hclq, hcard⟩ hov (fun v hv _ => hv), hKC', ?_,
      Finset.mem_insert_self y D, hyS, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact clq_mem_or_nb hC.1 hKC v hv
      · exact clq_mem_or_nb hclq hKC' v hv
    · intro v hv hvS
      rcases Finset.mem_union.mp hv with hv | hv
      · exact (hmeet ⟨v, hv, hvS⟩).elim
      · exact hv
    · intro v hv hvy
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_insert_of_mem ((hD v).mpr ⟨hv, hvy⟩)
      · exact hv

/-- One phase with anchor `x` at level `L + 1`: inside the link of `x`, reach the neighbours of `x`
at level `L`. A vertex dropped during the phase has level at least `L + 1`. -/
theorem phase (hs : ∀ u v, adj u v → adj v u) {K : Finset V} (ℓ : V → ℕ)
    (hdown : ∀ v, Nb adj Vx K v → ∀ k, ℓ v = k + 1 → ∃ u, Nb adj Vx K u ∧ adj v u ∧ ℓ u = k)
    (hlip : ∀ u v, Nb adj Vx K u → Nb adj Vx K v → adj u v → ℓ u ≤ ℓ v + 1)
    (inner : ∀ x, Nb adj Vx K x → PStmt adj Vx d (insert x K))
    (L : ℕ) (C : Finset V) (x : V) (hC : IsBag adj Vx d C) (hKC : K ⊆ C) (hxC : x ∈ C)
    (hxK : x ∉ K) (hℓ : ℓ x = L + 1) :
    ∃ (C₁ T₁ : Finset V) (y₁ : V), BP adj Vx d C C₁ T₁ ∧ K ⊆ C₁ ∧ y₁ ∈ C₁ ∧ Nb adj Vx K y₁ ∧
      ℓ y₁ = L ∧ (∀ v ∈ T₁, v ∉ C₁ → Nb adj Vx K v ∧ L + 1 ≤ ℓ v) ∧
      (∀ v ∈ T₁, adj v y₁ → v ∈ C₁) ∧ (∀ v ∈ T₁, v ∈ K ∨ Nb adj Vx K v) ∧
      (∀ v ∈ T₁, v ∈ K ∨ v = x ∨ adj v x) := by
  have hxN : Nb adj Vx K x := (clq_mem_or_nb hC.1 hKC x hxC).resolve_left hxK
  obtain ⟨u, huN, hxu, hℓu⟩ := hdown x hxN L hℓ
  obtain ⟨C₁, T₁, y₁, hbp, hsub, hT, hy₁, hSy, hfirst, hret⟩ :=
    inner x hxN C hC (ins_sub hxC hKC) (fun v => Nb adj Vx (insert x K) v ∧ ℓ v = L)
      (fun v h => h.1) ⟨u, nb_insert_iff.mpr ⟨hxu, huN⟩, hℓu⟩
  have hKC₁ : K ⊆ C₁ := fun w hw => hsub (Finset.mem_insert_of_mem hw)
  refine ⟨C₁, T₁, y₁, hbp, hKC₁, hy₁, (nb_insert_iff.mp hSy.1).2, hSy.2, ?_, hret, ?_, ?_⟩
  · intro v hv hvC
    rcases hT v hv with h | h
    · exact (hvC (hsub h)).elim
    · have hvN : Nb adj Vx K v := (nb_insert_iff.mp h).2
      have hadj : adj x v := (nb_insert_iff.mp h).1
      have h1 := hlip x v hxN hvN hadj
      have h2 : ℓ v ≠ L := fun e => hvC (hfirst v hv ⟨h, e⟩)
      exact ⟨hvN, by omega⟩
  · intro v hv
    rcases hT v hv with h | h
    · rcases Finset.mem_insert.mp h with h | h
      · right; rw [h]; exact hxN
      · left; exact h
    · right; exact (nb_insert_iff.mp h).2
  · intro v hv
    rcases hT v hv with h | h
    · rcases Finset.mem_insert.mp h with h | h
      · right; left; exact h
      · left; exact h
    · right; right; exact hs x v (nb_insert_iff.mp h).1

/-- The phases, by induction on the level of the anchor. -/
theorem PL (hs : ∀ u v, adj u v → adj v u) (hi : ∀ u, ¬ adj u u) {K : Finset V} (ℓ : V → ℕ)
    (S : V → Prop) (h0 : ∀ v, Nb adj Vx K v → (ℓ v = 0 ↔ S v))
    (hdown : ∀ v, Nb adj Vx K v → ∀ k, ℓ v = k + 1 → ∃ u, Nb adj Vx K u ∧ adj v u ∧ ℓ u = k)
    (hlip : ∀ u v, Nb adj Vx K u → Nb adj Vx K v → adj u v → ℓ u ≤ ℓ v + 1)
    (hSN : ∀ v, S v → Nb adj Vx K v)
    (inner : ∀ x, Nb adj Vx K x → PStmt adj Vx d (insert x K)) :
    ∀ k : ℕ, ∀ (C : Finset V) (x : V), IsBag adj Vx d C → K ⊆ C → x ∈ C → x ∉ K → ℓ x = k + 1 →
      ∃ (C' T : Finset V) (y : V), BP adj Vx d C C' T ∧ K ⊆ C' ∧
        (∀ v ∈ T, v ∈ K ∨ Nb adj Vx K v) ∧ y ∈ C' ∧ S y ∧ (∀ v ∈ T, S v → v ∈ C') ∧
        (∀ v ∈ T, adj v y → v ∈ C') ∧ (∀ v ∈ T, v ∈ K ∨ v = x ∨ adj v x ∨ ℓ v ≤ k + 1) := by
  intro k
  induction k with
  | zero =>
    intro C x hC hKC hxC hxK hℓ
    obtain ⟨C₁, T₁, y₁, hbp, hKC₁, hy₁, hy₁N, hℓy₁, hdrop, hret, hTK, hTx⟩ :=
      phase hs ℓ hdown hlip inner 0 C x hC hKC hxC hxK hℓ
    refine ⟨C₁, T₁, y₁, hbp, hKC₁, hTK, hy₁, (h0 y₁ hy₁N).mp hℓy₁, ?_, hret, ?_⟩
    · intro v hv hSv
      by_contra hvC
      obtain ⟨hvN, hl⟩ := hdrop v hv hvC
      have h1 := (h0 v hvN).mpr hSv
      omega
    · intro v hv
      rcases hTx v hv with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  | succ k ih =>
    intro C x hC hKC hxC hxK hℓ
    obtain ⟨C₁, T₁, y₁, hbp, hKC₁, hy₁, hy₁N, hℓy₁, hdrop, hret, hTK, hTx⟩ :=
      phase hs ℓ hdown hlip inner (k + 1) C x hC hKC hxC hxK hℓ
    have hy₁K : y₁ ∉ K := nb_not_mem hi hy₁N
    obtain ⟨C₂, T₂, y, hbp₂, hKC₂, hTK₂, hy, hSy, hfirst₂, hret₂, hseven₂⟩ :=
      ih C₁ y₁ hbp.bag_end hKC₁ hy₁ hy₁K hℓy₁
    have hj : ∀ v ∈ T₁, v ∈ T₂ → v ∈ C₁ := by
      intro v hv hv2
      by_contra hvC
      obtain ⟨hvN, hl⟩ := hdrop v hv hvC
      rcases hseven₂ v hv2 with h | h | h | h
      · exact nb_not_mem hi hvN h
      · exact hvC (by rw [h]; exact hy₁)
      · exact hvC (hret v hv h)
      · omega
    have hyN : Nb adj Vx K y := hSN y hSy
    have hy0 : ℓ y = 0 := (h0 y hyN).mpr hSy
    refine ⟨C₂, T₁ ∪ T₂, y, BP.comp hbp hbp₂ hj, hKC₂, ?_, hy, hSy, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hTK v hv
      · exact hTK₂ v hv
    · intro v hv hSv
      rcases Finset.mem_union.mp hv with hv | hv
      · by_cases hvC : v ∈ C₁
        · exact hfirst₂ v (hbp₂.start_sub hvC) hSv
        · obtain ⟨hvN, hl⟩ := hdrop v hv hvC
          have h1 := (h0 v hvN).mpr hSv
          omega
      · exact hfirst₂ v hv hSv
    · intro v hv hadj
      rcases Finset.mem_union.mp hv with hv | hv
      · by_cases hvC : v ∈ C₁
        · exact hret₂ v (hbp₂.start_sub hvC) hadj
        · obtain ⟨hvN, hl⟩ := hdrop v hv hvC
          have h1 := hlip v y hvN hyN hadj
          omega
      · exact hret₂ v hv hadj
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · rcases hTx v hv with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases hseven₂ v hv with h | h | h | h
        · exact Or.inl h
        · right; right; right
          rw [h]
          omega
        · rcases hTK₂ v hv with hK' | hvN
          · exact Or.inl hK'
          · have h1 := hlip v y₁ hvN hy₁N h
            right; right; right
            omega
        · right; right; right
          omega

/-- First reach in every context `K` with `|K| < d`. -/
theorem P_all (hs : ∀ u v, adj u v → adj v u) (hi : ∀ u, ¬ adj u u) (hlv : LvHyp adj Vx d) :
    ∀ r : ℕ, ∀ K : Finset V, IsClq adj Vx K → K.card + (r + 1) = d → PStmt adj Vx d K := by
  intro r
  induction r with
  | zero =>
    intro K hK hKd
    exact P_one hs hi K hKd
  | succ r ih =>
    intro K hK hKd C hC hKC S hS hSne
    obtain ⟨ℓ, h0, hdown, hlip⟩ := hlv K hK (by omega) S hS hSne
    obtain ⟨x, hxC, hxK⟩ : ∃ x ∈ C, x ∉ K := by
      by_contra hno
      have hss : C ⊆ K := by
        intro w hw
        by_contra hwK
        exact hno ⟨w, hw, hwK⟩
      have h1 := Finset.card_le_card hss
      have h2 := hC.2
      omega
    have hxN : Nb adj Vx K x := (clq_mem_or_nb hC.1 hKC x hxC).resolve_left hxK
    have inner : ∀ z, Nb adj Vx K z → PStmt adj Vx d (insert z K) := by
      intro z hz
      refine ih (insert z K) (clq_insert hs hK hz) ?_
      rw [card_ins (nb_not_mem hi hz)]
      omega
    by_cases hz : ℓ x = 0
    · have hSx : S x := (h0 x hxN).mp hz
      exact ⟨C, C, x, BP.refl hC, hKC, clq_mem_or_nb hC.1 hKC, hxC, hSx, fun v hv _ => hv,
        fun v hv _ => hv⟩
    · obtain ⟨k, hk⟩ : ∃ k, ℓ x = k + 1 := ⟨ℓ x - 1, by omega⟩
      obtain ⟨C', T, y, hbp, h1, h2, h3, h4, h5, h6, _⟩ :=
        PL hs hi ℓ S h0 hdown hlip hS inner k C x hC hKC hxC hxK hk
      exact ⟨C', T, y, hbp, h1, h2, h3, h4, h5, h6⟩

/-- From any bag containing the clique `K` to a bag containing a target `d`-clique `B ⊇ K`. -/
theorem Q_all (hs : ∀ u v, adj u v → adj v u) (hi : ∀ u, ¬ adj u u) (hlv : LvHyp adj Vx d) :
    ∀ r : ℕ, ∀ K : Finset V, IsClq adj Vx K → K.card + r = d → ∀ C : Finset V,
      IsBag adj Vx d C → K ⊆ C → ∀ B : Finset V, IsClq adj Vx B → B.card = d → K ⊆ B →
      ∃ (C' T : Finset V), BP adj Vx d C C' T ∧ B ⊆ C' ∧ (∀ v ∈ T, v ∈ K ∨ Nb adj Vx K v) := by
  intro r
  induction r with
  | zero =>
    intro K hK hKd C hC hKC B hB hBd hKB
    have hEq : K = B := Finset.eq_of_subset_of_card_le hKB (by omega)
    refine ⟨C, C, BP.refl hC, ?_, clq_mem_or_nb hC.1 hKC⟩
    rw [← hEq]
    exact hKC
  | succ r ih =>
    intro K hK hKd C hC hKC B hB hBd hKB
    obtain ⟨b, hbB, hbK⟩ : ∃ b ∈ B, b ∉ K := by
      by_contra hno
      have hss : B ⊆ K := by
        intro w hw
        by_contra hwK
        exact hno ⟨w, hw, hwK⟩
      have h1 := Finset.card_le_card hss
      omega
    obtain ⟨C₁, T₁, y, hbp, hK₁, hT₁, hy, hyS, _, hret⟩ :=
      P_all hs hi hlv r K hK (by omega) C hC hKC (fun v => v ∈ B ∧ v ∉ K)
        (fun v hv => (clq_mem_or_nb hB hKB v hv.1).resolve_left hv.2) ⟨b, hbB, hbK⟩
    have hyN : Nb adj Vx K y := (clq_mem_or_nb hB hKB y hyS.1).resolve_left hyS.2
    have hsub₁ : insert y K ⊆ C₁ := ins_sub hy hK₁
    have hsubB : insert y K ⊆ B := ins_sub hyS.1 hKB
    have hcardK : (insert y K).card + r = d := by
      rw [card_ins hyS.2]
      omega
    obtain ⟨C₂, T₂, hbp₂, hB₂, hT₂⟩ :=
      ih (insert y K) (clq_insert hs hK hyN) hcardK C₁ hbp.bag_end hsub₁ B hB hBd hsubB
    refine ⟨C₂, T₁ ∪ T₂, BP.comp hbp hbp₂ ?_, hB₂, ?_⟩
    · intro v hv hv2
      rcases hT₂ v hv2 with h | h
      · exact hsub₁ h
      · exact hret v hv (hs y v (nb_insert_iff.mp h).1)
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact hT₁ v hv
      · rcases hT₂ v hv with h | h
        · rcases Finset.mem_insert.mp h with h | h
          · right; rw [h]; exact hyN
          · left; exact h
        · right; exact (nb_insert_iff.mp h).2

/-- The core lemma: any two `d`-cliques are joined by a facet walk in which no removed vertex
returns. -/
theorem core (hs : ∀ u v, adj u v → adj v u) (hi : ∀ u, ¬ adj u u) (hlv : LvHyp adj Vx d)
    (A B : Finset V) (hA : IsClq adj Vx A) (hAd : A.card = d) (hB : IsClq adj Vx B)
    (hBd : B.card = d) : ∃ (X : Finset V) (m : ℕ), FW adj Vx A B X m := by
  have hE : IsClq adj Vx (∅ : Finset V) :=
    ⟨fun v hv => by simp at hv, fun u hu => by simp at hu⟩
  obtain ⟨C', T, hbp, hBC, _⟩ :=
    Q_all hs hi hlv d ∅ hE (by simp) A ⟨hA, by omega⟩ (Finset.empty_subset _) B hB hBd
      (Finset.empty_subset _)
  have hov : d ≤ (C' ∩ B).card + 1 := by
    have h1 : B ⊆ C' ∩ B := fun v hv => Finset.mem_inter.mpr ⟨hBC hv, hv⟩
    have h2 := Finset.card_le_card h1
    omega
  have hbp' := BP.snoc B hbp ⟨hB, by omega⟩ hov (fun v _ hv => hBC hv)
  obtain ⟨F', X, m, hfw, hF'B, hF'd, _, _⟩ := extract hbp' (Finset.Subset.refl A) hAd
  have hEq : F' = B := Finset.eq_of_subset_of_card_le hF'B (by omega)
  rw [hEq] at hfw
  exact ⟨X, m, hfw⟩

/-! ### Level functions from connectivity -/

theorem Rk_zero {N S : V → Prop} {v : V} : Rk adj N S 0 v ↔ S v := Iff.rfl

theorem Rk_succ {N S : V → Prop} {m : ℕ} {v : V} :
    Rk adj N S (m + 1) v ↔ ∃ u, N u ∧ adj v u ∧ Rk adj N S m u := Iff.rfl

theorem lv_of_conn (h : ConnHyp adj Vx d) : LvHyp adj Vx d := by
  intro K hK hKd S hS hSne
  obtain ⟨s, hs⟩ := hSne
  have hex : ∀ v, Nb adj Vx K v → ∃ m, Rk adj (Nb adj Vx K) S m v := by
    intro v hv
    have hr := h K hK hKd v s hv (hS s hs)
    clear hv
    induction hr with
    | refl => exact ⟨0, Rk_zero.mpr hs⟩
    | head ha hc hac hr ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, Rk_succ.mpr ⟨_, hc, hac, hm⟩⟩
  have hmin : ∀ v, ∃ n, Nb adj Vx K v →
      (Rk adj (Nb adj Vx K) S n v ∧ ∀ m, Rk adj (Nb adj Vx K) S m v → n ≤ m) := by
    intro v
    by_cases hv : Nb adj Vx K v
    · classical
      exact ⟨Nat.find (hex v hv), fun _ => ⟨Nat.find_spec (hex v hv),
        fun m hm => Nat.find_min' (hex v hv) hm⟩⟩
    · exact ⟨0, fun h' => (hv h').elim⟩
  choose ℓ hℓ using hmin
  refine ⟨ℓ, ?_, ?_, ?_⟩
  · intro v hv
    constructor
    · intro hz
      have h1 := (hℓ v hv).1
      rw [hz] at h1
      exact Rk_zero.mp h1
    · intro hSv
      have h1 := (hℓ v hv).2 0 (Rk_zero.mpr hSv)
      omega
  · intro v hv k hk
    have h1 := (hℓ v hv).1
    rw [hk] at h1
    obtain ⟨u, hu, hvu, hRu⟩ := Rk_succ.mp h1
    refine ⟨u, hu, hvu, ?_⟩
    have h2 := (hℓ u hu).2 k hRu
    have h3 : Rk adj (Nb adj Vx K) S (ℓ u + 1) v := Rk_succ.mpr ⟨u, hu, hvu, (hℓ u hu).1⟩
    have h4 := (hℓ v hv).2 _ h3
    omega
  · intro u v hu hv huv
    have h3 : Rk adj (Nb adj Vx K) S (ℓ v + 1) u := Rk_succ.mpr ⟨v, hv, huv, (hℓ v hv).1⟩
    exact (hℓ u hu).2 _ h3

end Lemmas

end SubflagHirsch
