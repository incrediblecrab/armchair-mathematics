```lean
namespace EscapeComplete

variable {X I K : Type*}

inductive Route (w : X → X → ℝ) : X → X → ℝ → Prop
  | edge (x y : X) : Route w x y (w x y)
  | join {x y z : X} {s t : ℝ} :
      Route w x y s → Route w y z t → Route w x z (s+t)

noncomputable def chainQ (w : X → X → ℝ) (x y : X) : ℝ :=
  sInf {c | Route w x y c}

theorem chainQ_spec (w : X → X → ℝ) (hn : ∀ x y, 0 ≤ w x y)
    (hd : ∀ x, w x x = 0) (hs : ∀ x y, w x y = w y x) :
    (∀ x y, 0 ≤ chainQ w x y) ∧ (∀ x, chainQ w x x = 0) ∧
    (∀ x y, chainQ w x y = chainQ w y x) ∧
    (∀ x y z, chainQ w x z ≤ chainQ w x y + chainQ w y z) ∧
    (∀ x y, chainQ w x y ≤ w x y) := by
  have pos {x y : X} {s : ℝ} (H : Route w x y s) : 0 ≤ s := by
    induction H with
    | edge x y => exact hn x y
    | join _ _ A B => exact add_nonneg A B
  have rev {x y : X} {s : ℝ} (H : Route w x y s) : Route w y x s := by
    induction H with
    | edge x y => simpa only [hs y x] using (Route.edge y x : Route w y x (w y x))
    | @join x y z s t _ _ A B => simpa only [add_comm t s] using Route.join B A
  have low {x y : X} {s : ℝ} (H : Route w x y s) : chainQ w x y ≤ s := by
    apply csInf_le _ H
    exact ⟨0, fun c hc => pos hc⟩
  have greatest {x y : X} {a : ℝ} (H : ∀ c, Route w x y c → a ≤ c) :
      a ≤ chainQ w x y :=
    le_csInf ⟨_, Route.edge x y⟩ H
  have nn (x y : X) : 0 ≤ chainQ w x y := greatest (fun _ hc => pos hc)
  have direct (x y : X) : chainQ w x y ≤ w x y := low (Route.edge x y)
  have flip (x y : X) : chainQ w x y ≤ chainQ w y x :=
    greatest (fun _ hc => low (rev hc))
  refine ⟨nn, fun x => le_antisymm ((direct x x).trans (hd x).le) (nn x x),
    fun x y => le_antisymm (flip x y) (flip y x), ?_, direct⟩
  intro x y z
  apply sub_le_iff_le_add.mp
  apply greatest
  intro a ha
  apply sub_le_iff_le_add.mpr
  rw [add_comm a]
  apply sub_le_iff_le_add.mp
  apply greatest
  intro b hb
  linarith only [low (Route.join ha hb)]

noncomputable def cut (h : ℝ) (q : X → X → ℝ) (B : Set X) (x : X) : ℝ :=
  sInf (insert h ((fun z => q x z) '' B))

theorem cut_lower {h v : ℝ} {q : X → X → ℝ} {B : Set X} {x : X}
    (hv : v ≤ h) (hz : ∀ z ∈ B, v ≤ q x z) : v ≤ cut h q B x := by
  apply le_csInf ⟨h, Set.mem_insert _ _⟩
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ⟨z, hB, rfl⟩
  · exact hv
  · exact hz z hB

theorem cut_upper {h : ℝ} {q : X → X → ℝ} (hh : 0 ≤ h)
    (hq : ∀ x z, 0 ≤ q x z) (B : Set X) (x : X) :
    cut h q B x ≤ h ∧ ∀ z ∈ B, cut h q B x ≤ q x z := by
  have hb : BddBelow (insert h ((fun z => q x z) '' B)) := by
    refine ⟨0, ?_⟩
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ⟨z, _, rfl⟩
    · exact hh
    · exact hq x z
  exact ⟨csInf_le hb (Set.mem_insert _ _),
    fun z hz => csInf_le hb (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)⟩

theorem colored_cut {C : Type*} [PseudoMetricSpace X] (h : ℝ) (hh : 0 < h)
    (q : X → X → ℝ) (hq : ∀ x z, 0 ≤ q x z) (hself : ∀ x, q x x = 0)
    (hsym : ∀ x y, q x y = q y x)
    (htri : ∀ x y z, q x z ≤ q x y + q y z)
    (E : X → ℝ) (hcap : ∀ x, E x ≤ h)
    (hesc : ∀ x z, h / 8 ≤ dist x z → E x ≤ q x z)
    (site : C → X) (col : C → K)
    (hnet : ∀ x, ∃ c, dist x (site c) ≤ h / 8)
    (hsep : ∀ c c', c ≠ c' → col c = col c' → 3*h ≤ dist (site c) (site c')) :
    ∃ G : K → X → ℝ,
      (∀ k x y, |G k x - G k y| ≤ h ∧ |G k x - G k y| ≤ q x y) ∧
      ∀ x y, h ≤ dist x y → dist x y < 2*h →
        ∃ k, max (E x) (E y) ≤ |G k x - G k y| := by
  let B (k : K) : Set X := {z | ∀ c, col c = k → h/4 ≤ dist z (site c)}
  let G (k : K) (x : X) := cut h q (B k) x
  have lo (k : K) (x : X) : 0 ≤ G k x := cut_lower hh.le (fun z _ => hq x z)
  have hi (k : K) (x : X) := cut_upper hh.le hq (B k) x
  have delta (k : K) (x y : X) : G k x - q x y ≤ G k y := by
    apply cut_lower
    · have H : G k x ≤ h := (hi k x).1
      linarith [hq x y]
    · intro z hz
      have H : G k x ≤ q x z := (hi k x).2 z hz
      linarith [htri x y z]
  have detect (x y : X) (L : h ≤ dist x y) (U : dist x y < 2*h) :
      ∃ k, E x ≤ |G k x - G k y| := by
    obtain ⟨c, hc⟩ := hnet x
    have hy : y ∈ B (col c) := by
      intro c' hc'
      by_cases he : c' = c
      · subst c'
        have T := dist_triangle x (site c) y
        rw [dist_comm (site c) y] at T
        linarith
      · have A := dist_triangle (site c) x (site c')
        rw [dist_comm (site c) x] at A
        linarith [dist_triangle x y (site c'), hsep c c' (Ne.symm he) hc'.symm]
    have zero : G (col c) y = 0 := by
      apply le_antisymm _ (lo _ _)
      exact ((hi (col c) y).2 y hy).trans (hself y).le
    have lower : E x ≤ G (col c) x := by
      apply cut_lower (hcap x)
      intro z hz
      apply hesc
      have Z : h/4 ≤ dist z (site c) := hz c rfl
      have T := dist_triangle z x (site c)
      rw [dist_comm z x] at T
      linarith
    refine ⟨col c, ?_⟩
    rw [zero, sub_zero, abs_of_nonneg (lo _ _)]
    exact lower
  refine ⟨G, ?_, ?_⟩
  · intro k x y
    have Hx : G k x ≤ h := (hi k x).1
    have Hy : G k y ≤ h := (hi k y).1
    have A := delta k x y
    have D := delta k y x
    rw [hsym y x] at D
    exact ⟨abs_le.mpr ⟨by linarith [lo k x], by linarith [lo k y]⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · intro x y L U
    rcases le_total (E y) (E x) with H | H
    · simpa only [max_eq_left H] using detect x y L U
    · rw [dist_comm x y] at L U
      simpa only [max_eq_right H, abs_sub_comm (G _ y) (G _ x)] using detect y x L U

private theorem finite_net [PseudoMetricSpace X]
    (r : ℝ) (hr : 0 ≤ r) (A : Finset X) :
    ∃ T : Finset X,
      (∀ x ∈ A, ∃ c ∈ T, dist x c ≤ r) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → r ≤ dist u v := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert a A _ ih =>
    obtain ⟨T, cover, sep⟩ := ih
    by_cases H : ∃ c ∈ T, dist a c ≤ r
    · refine ⟨T, ?_, sep⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact H
      · exact cover x hx
    · have far (c : X) (hc : c ∈ T) : r ≤ dist a c :=
        (lt_of_not_ge (fun bad => H ⟨c, hc, bad⟩)).le
      refine ⟨insert a T, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨x, Finset.mem_insert_self .., by simpa using hr⟩
        · obtain ⟨c, hc, hc'⟩ := cover x hx
          exact ⟨c, Finset.mem_insert_of_mem hc, hc'⟩
      · intro u hu v hv huv
        rcases Finset.mem_insert.mp hu with hu | hu
        · subst u
          exact far v ((Finset.mem_insert.mp hv).resolve_left huv.symm)
        · rcases Finset.mem_insert.mp hv with hv | hv
          · subst v
            rw [dist_comm]
            exact far u hu
          · exact sep u hu v hv huv

theorem colored_net {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (h : ℝ) (hh : 0 < h) :
    ∃ T : Finset S, ∃ col : T → Fin (b^6),
      (∀ x : S, ∃ c : T, dist x (c : S) ≤ h/8) ∧
      ∀ c c' : T, c ≠ c' → col c = col c' → 3*h ≤ dist (c : S) (c' : S) := by
  classical
  obtain ⟨T, cover, sep⟩ := finite_net (h/8) (by positivity) (Finset.univ : Finset S)
  have color (A : Finset S) (hA : A ⊆ T) :
      ∃ f : S → ℕ, (∀ z ∈ A, f z < b^6) ∧
        ∀ u ∈ A, ∀ v ∈ A, u ≠ v → dist u v < 3*h → f u ≠ f v := by
    induction A using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert a A ha ih =>
      have subA : A ⊆ T := fun z hz => hA (Finset.mem_insert_of_mem hz)
      obtain ⟨f, bound, diff⟩ := ih subA
      let close := A.filter (fun z => dist z a < 3*h)
      have inA {z : S} (hz : z ∈ close) : z ∈ A := (Finset.mem_filter.mp hz).1
      have inside : insert a close ⊆ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hA (Finset.mem_insert_self ..)
        · exact subA (inA hz)
      have pack : (insert a close).card ≤ b^6 := by
        apply prism_pack_labels hb (fun z : S => z) (h/16) (by positivity) 6 a (insert a close)
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · simp only [dist_self]
            positivity
          · have H : dist z a < 3*h := (Finset.mem_filter.mp hz).2
            linarith only [H, hh]
        · intro u hu v hv huv
          linarith only [sep u (inside hu) v (inside hv) huv]
      have na : a ∉ close := fun hz => ha (inA hz)
      have card : close.card + 1 ≤ b^6 := by simpa [na] using pack
      have missing : ∃ j ∈ Finset.range (b^6), j ∉ close.image f := by
        by_contra no
        have sub : Finset.range (b^6) ⊆ close.image f := by
          intro j hj
          by_contra bad
          exact no ⟨j, hj, bad⟩
        have L : (Finset.range (b^6)).card ≤ close.card :=
          (Finset.card_le_card sub).trans Finset.card_image_le
        rw [Finset.card_range] at L
        omega
      obtain ⟨j, hj, miss⟩ := missing
      have fresh (z : S) (hz : z ∈ A) (hn : dist z a < 3*h) : j ≠ f z :=
        fun he => miss (Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hn⟩, he.symm⟩)
      let F (z : S) := if z = a then j else f z
      refine ⟨F, ?_, ?_⟩
      · intro z hz
        by_cases he : z = a
        · simpa [F, he] using Finset.mem_range.mp hj
        · simpa [F, he] using bound z ((Finset.mem_insert.mp hz).resolve_left he)
      · intro u hu v hv huv near
        by_cases he : u = a
        · subst u
          have ne : v ≠ a := huv.symm
          have hz := (Finset.mem_insert.mp hv).resolve_left ne
          simpa [F, ne] using fresh v hz (by rwa [dist_comm])
        · have hz := (Finset.mem_insert.mp hu).resolve_left he
          by_cases he' : v = a
          · subst v
            simpa [F, he] using (fresh u hz near).symm
          · have hw := (Finset.mem_insert.mp hv).resolve_left he'
            simpa [F, he, he'] using diff u hz v hw huv near
  obtain ⟨f, hf, diff⟩ := color T (fun _ hx => hx)
  let col (c : T) : Fin (b^6) := ⟨f c, hf c c.property⟩
  refine ⟨T, col, ?_, ?_⟩
  · intro x
    obtain ⟨c, hc, near⟩ := cover x (Finset.mem_univ _)
    exact ⟨⟨c, hc⟩, near⟩
  · intro c c' ne eq
    apply le_of_not_gt
    intro near
    exact diff c c.property c' c'.property (fun he => ne (Subtype.ext he)) near
      (congrArg Fin.val eq)

private theorem envelope (d ρ : ℝ) (hd : 0 ≤ d) (hρ : ρ < 1)
    (h t a : ℕ → ℝ) (n : ℕ) (hh : ∀ i, 0 ≤ h i) (ht : ∀ i, 0 ≤ t i)
    (step : ∀ i, h (i+1) = 2*h i) (decay : ∀ i, t (i+1) = ρ*t i)
    (cross : ∀ i, d ≤ h i → t i ≤ d)
    (small : ∀ i < n, a i ≤ h i) (large : ∀ i < n, a i ≤ t i) :
    (∑ i ∈ Finset.range n, a i) ≤ (2 + 1/(1-ρ))*d := by
  let cap := 2*d + d/(1-ρ)
  let B (i : ℕ) := if h i ≤ d then h i else cap - t i/(1-ρ)
  have den : 0 < 1-ρ := sub_pos.mpr hρ
  have caplo : 2*d ≤ cap := by
    dsimp [cap]
    linarith only [div_nonneg hd den.le]
  have high (i : ℕ) (hi : d ≤ h i) : 2*d ≤ cap - t i/(1-ρ) := by
    dsimp [cap]
    linarith only [div_le_div_of_nonneg_right (cross i hi) den.le]
  have base : 0 ≤ B 0 := by
    dsimp [B]
    split_ifs with hi
    · exact hh 0
    · linarith only [hd, high 0 (le_of_not_ge hi)]
  have paid (m : ℕ) (hm : m ≤ n) : (∑ i ∈ Finset.range m, a i) ≤ B m := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      have lt : m < n := by omega
      have prev := ih lt.le
      rw [Finset.sum_range_succ]
      by_cases last : h (m+1) ≤ d
      · have first : h m ≤ d := by linarith only [step m, last, hh m]
        simp only [B, if_pos first] at prev
        simp only [B, if_pos last]
        linarith only [prev, small m lt, step m]
      · simp only [B, if_neg last]
        by_cases first : h m ≤ d
        · simp only [B, if_pos first] at prev
          linarith only [prev, small m lt, first, high (m+1) (le_of_not_ge last)]
        · simp only [B, if_neg first] at prev
          have pay : t m/(1-ρ) - t (m+1)/(1-ρ) = t m := by
            rw [decay]
            field_simp [den.ne']
            <;> ring
          linarith only [prev, pay, large m lt]
  have top : B n ≤ cap := by
    dsimp [B]
    split_ifs with hi
    · linarith only [hi, hd, caplo]
    · linarith only [div_nonneg (ht n) den.le]
  calc
    _ ≤ B n := paid n le_rfl
    _ ≤ cap := top
    _ = _ := by dsimp [cap]; ring

noncomputable def glueConst (p : ℝ) : ℝ :=
  if p = 2 then 3 else 2 + 1/(1-(2:ℝ)^(1-p))

private theorem rho_lt {p : ℝ} (hp : 1 < p) : (2:ℝ)^(1-p) < 1 := calc
  _ < (2:ℝ)^(0:ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  _ = 1 := Real.rpow_zero _

theorem scalar_glue [PseudoMetricSpace X]
    (p : ℝ) (hp : 1 < p) (h : ℕ → ℝ) (hh : ∀ i, 0 < h i)
    (step : ∀ i, h (i+1) = 2*h i) (n : ℕ) (G : ℕ → X → ℝ)
    (osc : ∀ i < n, ∀ x y, |G i x - G i y| ≤ h i)
    (smooth : ∀ i < n, ∀ x y, |G i x - G i y| ≤ dist x y ^ p / h i ^ (p-1)) :
    ∀ x y, |(∑ i ∈ Finset.range n, G i x) - (∑ i ∈ Finset.range n, G i y)| ≤
      glueConst p * dist x y := by
  intro x y
  by_cases eq2 : p = 2
  · subst p
    simp only [glueConst, if_pos rfl]
    apply route_dyadic_scalar_glue n h hh step G osc ?_ x y
    intro i hi u v
    have H := smooth i hi u v
    rw [show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] at H
    convert H using 1 <;> norm_num
  rw [glueConst, if_neg eq2]
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  let ρ := (2:ℝ)^(1-p)
  let t (i : ℕ) := d^p / h i ^ (p-1)
  have ht (i : ℕ) : 0 ≤ t i :=
    div_nonneg (Real.rpow_nonneg hd _) (Real.rpow_nonneg (hh i).le _)
  have decay (i : ℕ) : t (i+1) = ρ*t i := by
    dsimp [t, ρ]
    rw [step, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hh i).le,
      show 1-p = -(p-1) by ring, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    have A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (p-1)).ne'
    have B := (Real.rpow_pos_of_pos (hh i) (p-1)).ne'
    field_simp [A, B]
    <;> ring
  have cross (i : ℕ) (hi : d ≤ h i) : t i ≤ d := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (hh i) _)).mpr
    rcases eq_or_lt_of_le hd with hz | hpos
    · rw [← hz, Real.zero_rpow (by linarith : p ≠ 0), zero_mul]
    · calc
        d^p = d^((1:ℝ)+(p-1)) := by rw [show (1:ℝ)+(p-1) = p by ring]
        _ = d*d^(p-1) := by rw [Real.rpow_add hpos, Real.rpow_one]
        _ ≤ d*h i^(p-1) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd hi (by linarith)) hd
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact envelope d ρ hd (rho_lt hp) h t (fun i => |G i x - G i y|) n
    (fun i => (hh i).le) ht step decay cross
    (fun i hi => osc i hi x y) (fun i hi => smooth i hi x y)

private theorem aggregate [PseudoMetricSpace X] [Fintype K]
    (A : Finset I) (w : I → ℝ) (hw : ∀ j ∈ A, 0 ≤ w j)
    (x y : I → X) (n : ℕ) (level : I → ℕ) (hl : ∀ j ∈ A, level j < n)
    (G : ℕ → K → X → ℝ) (C M : ℝ) (hC : 0 < C)
    (glue : ∀ k (s : ℕ → ℝ), (∀ i, |s i| = 1) → ∀ u v : X,
      |(∑ i ∈ Finset.range n, s i * G i k u) -
       (∑ i ∈ Finset.range n, s i * G i k v)| ≤ C * dist u v)
    (hM : ∀ g : X → ℝ, (∀ u v, |g u - g v| ≤ dist u v) →
      (∑ j ∈ A, w j * |g (x j) - g (y j)|) ≤ M)
    (score : I → ℝ)
    (detect : ∀ j ∈ A, ∃ k : K,
      score j ≤ |G (level j) k (x j) - G (level j) k (y j)|) :
    (∑ j ∈ A, w j * score j) ≤ (Fintype.card K : ℝ) * (C*M) := by
  classical
  let v (k : K) (i : ℕ) (j : I) := G i k (x j) - G i k (y j)
  have single (k : K) : (∑ j ∈ A, w j * |v k (level j) j|) ≤ C*M := by
    obtain ⟨s, hs, pay⟩ := route_select_signs A w hw (v k) level n hl
    let F (z : X) := ∑ i ∈ Finset.range n, s i * G i k z
    have normed (u z : X) : |F u / C - F z / C| = |F u - F z| / C := by
      rw [← sub_div, abs_div, abs_of_pos hC]
    have lip (u z : X) : |F u / C - F z / C| ≤ dist u z := by
      rw [normed]
      exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using glue k s hs u z)
    have cap := hM (fun u => F u / C) lip
    simp only [normed, ← mul_div_assoc, ← Finset.sum_div] at cap
    have eqv (j : I) :
        (∑ i ∈ Finset.range n, s i * v k i j) = F (x j) - F (y j) := by
      simp only [F, v, mul_sub, Finset.sum_sub_distrib]
    apply pay.trans
    simp only [eqv]
    simpa only [mul_comm M C] using (div_le_iff₀ hC).mp cap
  calc
    _ ≤ ∑ j ∈ A, ∑ k : K, w j * |v k (level j) j| := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨k, hk⟩ := detect j hj
      have hk' : w j * score j ≤ w j * |v k (level j) j| :=
        mul_le_mul_of_nonneg_left hk (hw j hj)
      exact hk'.trans (Finset.single_le_sum
        (f := fun c : K => w j * |v c (level j) j|)
        (fun c _ => mul_nonneg (hw j hj) (abs_nonneg _)) (Finset.mem_univ k))
    _ = ∑ k : K, ∑ j ∈ A, w j * |v k (level j) j| := Finset.sum_comm
    _ ≤ ∑ _k : K, C*M := Finset.sum_le_sum (fun k _ => single k)
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def escapeRatio [PseudoMetricSpace X] (p h : ℝ) (x : X) : ℝ :=
  cut 1 (fun u z : X => chainQ (fun v t : X => dist v t ^ p) u z / h^p)
    {z | h/8 ≤ dist x z} x

theorem finite_endpoint_escape {S : Set RealL2} [Fintype S] {b : ℕ}
    (hb : DoublingAtMost S b) (p : ℝ) (hp : 1 < p)
    (A : Finset I) (w : I → ℝ) (hw : ∀ j ∈ A, 0 ≤ w j) (x y : I → S)
    (h : ℕ → ℝ) (hh : ∀ i, 0 < h i) (step : ∀ i, h (i+1) = 2*h i)
    (n : ℕ) (level : I → ℕ) (hl : ∀ j ∈ A, level j < n)
    (band : ∀ j ∈ A, h (level j) ≤ dist (x j) (y j) ∧ dist (x j) (y j) < 2*h (level j))
    (M : ℝ) (hM : ∀ g : S → ℝ, (∀ u v, |g u - g v| ≤ dist u v) →
      (∑ j ∈ A, w j * |g (x j) - g (y j)|) ≤ M) :
    (∑ j ∈ A, w j * dist (x j) (y j) *
      max (escapeRatio p (h (level j)) (x j)) (escapeRatio p (h (level j)) (y j))) ≤
        2 * ((b^6 : ℕ) : ℝ) * glueConst p * M := by
  classical
  let W (u v : S) := dist u v ^ p
  let Q := chainQ W
  obtain ⟨qnn, qdiag, qsym, qtri, qdir⟩ := chainQ_spec W
    (fun u v => Real.rpow_nonneg dist_nonneg p)
    (fun u => by simp [W, Real.zero_rpow (by linarith : p ≠ 0)])
    (fun u v => by dsimp [W]; rw [dist_comm])
  let R (i : ℕ) (u : S) := escapeRatio p (h i) u
  let den (i : ℕ) := h i ^ (p-1)
  have dpos (i : ℕ) : 0 < den i := Real.rpow_pos_of_pos (hh i) _
  have splitpow (i : ℕ) : h i ^ p = h i * den i := calc
    _ = h i ^ ((1:ℝ) + (p-1)) := by rw [show (1:ℝ)+(p-1) = p by ring]
    _ = _ := by rw [Real.rpow_add (hh i), Real.rpow_one]
  have nq (i : ℕ) (u z : S) : 0 ≤ Q u z / h i ^ p :=
    div_nonneg (qnn u z) (Real.rpow_nonneg (hh i).le p)
  have rnn (i : ℕ) (u : S) : 0 ≤ R i u :=
    cut_lower (by norm_num : (0:ℝ) ≤ 1) (fun z _ => nq i u z)
  have caps (i : ℕ) (u : S) : R i u ≤ 1 ∧
      ∀ z : S, h i/8 ≤ dist u z → R i u ≤ Q u z / h i ^ p :=
    cut_upper (by norm_num : (0:ℝ) ≤ 1) (nq i) {z | h i/8 ≤ dist u z} u
  have atScale (i : ℕ) : ∃ G : Fin (b^6) → S → ℝ,
      (∀ k u v, |G k u - G k v| ≤ h i ∧ |G k u - G k v| ≤ Q u v / den i) ∧
      ∀ u v : S, h i ≤ dist u v → dist u v < 2*h i →
        ∃ k, max (h i * R i u) (h i * R i v) ≤ |G k u - G k v| := by
    obtain ⟨T, col, net, sep⟩ := colored_net hb (h i) (hh i)
    apply colored_cut (h i) (hh i) (fun u v => Q u v / den i)
      (fun u v => div_nonneg (qnn u v) (dpos i).le)
      (fun u => by dsimp [Q]; rw [qdiag, zero_div])
      (fun u v => by dsimp [Q]; rw [qsym u v])
      (fun u v z => by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (qtri u v z) (dpos i).le)
      (fun u => h i * R i u) _ _ (fun c : T => (c : S)) col net sep
    · intro u
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (caps i u).1 (hh i).le
    · intro u z hz
      apply (le_div_iff₀ (dpos i)).mpr
      calc
        h i * R i u * den i = R i u * h i ^ p := by rw [splitpow]; ring
        _ ≤ Q u z := (le_div_iff₀ (Real.rpow_pos_of_pos (hh i) _)).mp ((caps i u).2 z hz)
  choose G regular detect using atScale
  let r (j : I) := max (R (level j) (x j)) (R (level j) (y j))
  have Cpos : 0 < glueConst p := by
    unfold glueConst
    split_ifs
    · norm_num
    · have H := sub_pos.mpr (rho_lt hp)
      positivity
  have paid : (∑ j ∈ A, w j * (h (level j) * r j)) ≤
      ((b^6 : ℕ) : ℝ) * (glueConst p * M) := by
    have witness (j : I) (hj : j ∈ A) :
        ∃ k, h (level j) * r j ≤ |G (level j) k (x j) - G (level j) k (y j)| := by
      obtain ⟨k, H⟩ := detect (level j) (x j) (y j) (band j hj).1 (band j hj).2
      refine ⟨k, ?_⟩
      rcases le_total (R (level j) (x j)) (R (level j) (y j)) with L | L
      · exact (by simpa only [r, max_eq_right L] using
          (le_max_right (h (level j) * R (level j) (x j)) _).trans H)
      · exact (by simpa only [r, max_eq_left L] using
          (le_max_left _ (h (level j) * R (level j) (y j))).trans H)
    have glue (k : Fin (b^6)) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1) :=
      scalar_glue p hp h hh step n (fun i z => s i * G i k z)
    have glued (k : Fin (b^6)) (s : ℕ → ℝ) (hs : ∀ i, |s i| = 1) :
        ∀ u v, |(∑ i ∈ Finset.range n, s i * G i k u) -
          (∑ i ∈ Finset.range n, s i * G i k v)| ≤ glueConst p * dist u v := by
      apply glue k s hs
      · intro i _ u v
        rw [← mul_sub, abs_mul, hs, one_mul]
        exact (regular i k u v).1
      · intro i _ u v
        rw [← mul_sub, abs_mul, hs, one_mul]
        exact (regular i k u v).2.trans (div_le_div_of_nonneg_right (qdir u v) (dpos i).le)
    simpa only [Fintype.card_fin] using aggregate A w hw x y n level hl G
      (glueConst p) M Cpos glued hM (fun j => h (level j) * r j) witness
  calc
    _ ≤ ∑ j ∈ A, 2 * (w j * (h (level j) * r j)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hr : 0 ≤ r j := (rnn _ _).trans (le_max_left _ _)
      have H := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (band j hj).2.le (hw j hj)) hr
      change w j * dist (x j) (y j) * r j ≤ _
      linarith only [H]
    _ = 2 * (∑ j ∈ A, w j * (h (level j) * r j)) := (Finset.mul_sum ..).symm
    _ ≤ 2 * (((b^6 : ℕ) : ℝ) * (glueConst p*M)) :=
      mul_le_mul_of_nonneg_left paid (by norm_num)
    _ = _ := by ring

end EscapeComplete
```
