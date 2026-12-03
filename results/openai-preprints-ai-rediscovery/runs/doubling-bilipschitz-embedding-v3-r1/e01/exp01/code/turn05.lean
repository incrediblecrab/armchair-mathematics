import Mathlib

namespace Problem

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def DoublingAtMost (S : Set RealL2) (bound : ℕ) : Prop :=
  ∀ x : S, ∀ r : ℝ, 0 < r →
    ∃ centers : Finset S, centers.card ≤ bound ∧
      ∀ y : S, dist y x < r → ∃ c ∈ centers, dist y c < r / 2

def IsDoubling (S : Set RealL2) : Prop :=
  ∃ bound : ℕ, DoublingAtMost S bound

def AdmitsBiLipschitzEmbedding (S : Set RealL2) (k : ℕ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k),
    ∃ a : ℝ, 0 < a ∧ ∃ D : ℝ, 1 ≤ D ∧
      ∀ x y : S, a * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ D * a * dist x y

def P : Prop :=
  ∀ S : Set RealL2, IsDoubling S → ∃ k : ℕ, AdmitsBiLipschitzEmbedding S k


def UnitFits (S : Set RealL2) (k : ℕ) (D : ℝ) : Prop :=
  ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y : S,
    dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D * dist x y

def FiniteUniform : Prop :=
  ∀ b : ℕ, ∃ k : ℕ, ∃ D : ℝ, 1 ≤ D ∧
    ∀ T : Finset RealL2, DoublingAtMost (T : Set RealL2) b → UnitFits T k D

theorem doublingAtMost_subset_sq {S T : Set RealL2} {b : ℕ}
    (hTS : T ⊆ S) (hS : DoublingAtMost S b) : DoublingAtMost T (b ^ 2) := by
  classical
  intro x r hr
  let i : T → S := fun y => ⟨y.val, hTS y.property⟩
  obtain ⟨A, hA, hAc⟩ := hS (i x) r hr
  have hcov := fun z : S => hS z (r / 2) (half_pos hr)
  choose B hB hBc using hcov
  let Q : Finset S := A.biUnion B
  have hQ : Q.card ≤ b ^ 2 := calc
    Q.card ≤ ∑ z ∈ A, (B z).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ A, b := Finset.sum_le_sum (fun z _ => hB z)
    _ = A.card * b := by simp
    _ ≤ b ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right b hA
  let pick (z : S) : T :=
    if h : ∃ t : T, dist (i t) z < r / 2 / 2 then h.choose else x
  refine ⟨Q.image pick, Finset.card_image_le.trans hQ, ?_⟩
  intro y hy
  obtain ⟨u, hu, hyu⟩ := hAc (i y) hy
  obtain ⟨v, hv, hyv⟩ := hBc u (i y) hyu
  refine ⟨pick v, Finset.mem_image_of_mem pick (Finset.mem_biUnion.mpr ⟨u, hu, hv⟩), ?_⟩
  have he : ∃ t : T, dist (i t) v < r / 2 / 2 := ⟨y, hyv⟩
  have hp : dist (i (pick v)) v < r / 2 / 2 := by
    simpa only [pick, dif_pos he] using he.choose_spec
  change dist (i y) (i (pick v)) < r / 2
  calc
    _ ≤ dist (i y) v + dist v (i (pick v)) := dist_triangle _ _ _
    _ < r / 2 := by rw [dist_comm v (i (pick v))]; linarith

theorem finite_closed_constraints {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : I → Set X) (hC : ∀ j, IsClosed (C j))
    (hF : ∀ s : Finset I, ∃ x : X, ∀ j ∈ s, x ∈ C j) :
    ∃ x : X, ∀ j, x ∈ C j := by
  classical
  by_contra hn
  have hcover : Set.univ ⊆ ⋃ j, (C j)ᶜ := by
    intro x _
    by_contra hx
    apply hn
    refine ⟨x, fun j => ?_⟩
    by_contra hj
    exact hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun j => (C j)ᶜ)
    (fun j => (hC j).isOpen_compl) hcover
  obtain ⟨x, hx⟩ := hF s
  have hm := hs (Set.mem_univ x)
  simp only [Set.mem_iUnion, Set.mem_compl_iff] at hm
  obtain ⟨j, hj, hnot⟩ := hm
  exact hnot (hx j hj)

theorem unitFits_of_finite_restrictions {S : Set RealL2} {k : ℕ} {D : ℝ}
    (hD : 0 ≤ D)
    (hfin : ∀ T : Finset RealL2, (T : Set RealL2) ⊆ S → UnitFits T k D) :
    UnitFits S k D := by
  classical
  by_cases hn : Nonempty S
  swap
  · exact ⟨fun x => (hn ⟨x⟩).elim, fun x => (hn ⟨x⟩).elim⟩
  let o : S := hn.some
  let E := EuclideanSpace ℝ (Fin k)
  let V (z : S) := ↥(Metric.closedBall (0 : E) (D * dist z o))
  let _ : ∀ z : S, CompactSpace (V z) := fun z =>
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) (D * dist z o))
  let C (p : S × S) : Set (∀ z, V z) := {f |
    dist p.1 p.2 ≤ dist (f p.1).val (f p.2).val ∧
      dist (f p.1).val (f p.2).val ≤ D * dist p.1 p.2}
  have hC (p : S × S) : IsClosed (C p) := by
    have hc (z : S) : Continuous (fun f : (∀ w, V w) => (f z).val) :=
      continuous_subtype_val.comp (continuous_apply z)
    exact (isClosed_le continuous_const ((hc p.1).dist (hc p.2))).inter
      (isClosed_le ((hc p.1).dist (hc p.2)) continuous_const)
  have hF (s : Finset (S × S)) : ∃ f, ∀ j ∈ s, f ∈ C j := by
    let F : Finset S := insert o ((s.image Prod.fst) ∪ (s.image Prod.snd))
    let T : Finset RealL2 := F.image (fun z : S => z.val)
    have memT {z : S} (hz : z ∈ F) : z.val ∈ T := Finset.mem_image_of_mem _ hz
    have ho : o.val ∈ T := memT (Finset.mem_insert_self _ _)
    have hTS : (T : Set RealL2) ⊆ S := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp (show z ∈ T from hz)
      exact w.property
    obtain ⟨g, hg⟩ := hfin T hTS
    let v (z : S) : E :=
      if h : z.val ∈ T then g ⟨z.val, h⟩ - g ⟨o.val, ho⟩ else 0
    have hv (z w : S) (hz : z.val ∈ T) (hw : w.val ∈ T) :
        dist z w ≤ dist (v z) (v w) ∧ dist (v z) (v w) ≤ D * dist z w := by
      have he : dist (v z) (v w) = dist (g ⟨z.val, hz⟩) (g ⟨w.val, hw⟩) := by
        simp only [v, dif_pos hz, dif_pos hw]
        exact dist_sub_right _ _ _
      rw [he]
      exact hg ⟨z.val, hz⟩ ⟨w.val, hw⟩
    have hzero : v o = 0 := by simp [v, ho]
    refine ⟨fun z => ⟨v z, ?_⟩, ?_⟩
    · change dist (v z) 0 ≤ D * dist z o
      by_cases hz : z.val ∈ T
      · simpa only [hzero] using (hv z o hz ho).2
      · simpa [v, hz] using (mul_nonneg hD (dist_nonneg : 0 ≤ dist z o))
    · intro p hp
      exact hv p.1 p.2
        (memT (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem Prod.fst hp))))
        (memT (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem Prod.snd hp))))
  obtain ⟨f, hf⟩ := finite_closed_constraints C hC hF
  exact ⟨fun z => (f z).val, fun z w => hf (z,w)⟩

theorem finiteUniform_implies_P (h : FiniteUniform) : P := by
  intro S hS
  obtain ⟨b, hb⟩ := hS
  obtain ⟨k, D, hD, hfin⟩ := h (b ^ 2)
  have hall : UnitFits S k D := by
    apply unitFits_of_finite_restrictions (by linarith)
    exact fun T hTS => hfin T (doublingAtMost_subset_sq hTS hb)
  obtain ⟨f, hf⟩ := hall
  exact ⟨k, f, 1, by norm_num, D, hD, fun x y => by simpa using hf x y⟩

theorem doublingAtMost_glued {S : Set RealL2} {G : ℕ → Set RealL2}
    {b : ℕ} {t : ℕ → ℝ} {o : ℕ → RealL2}
    (ht : ∀ n, 0 < t n) (h4 : ∀ i j : ℕ, i < j → 4 * t j ≤ t i)
    (hz : (0 : RealL2) ∈ S) (hi : ∀ n, G n ⊆ S) (ho : ∀ n, o n ∈ G n)
    (hcover : ∀ y ∈ S, y = 0 ∨ ∃ n, y ∈ G n)
    (hgeom : ∀ n y, y ∈ G n →
      15 * t n / 16 ≤ dist y 0 ∧ dist y 0 ≤ 17 * t n / 16 ∧
      dist y (o n) ≤ t n / 16)
    (hb : ∀ n, DoublingAtMost (G n) b) : DoublingAtMost S (max b 3) := by
  classical
  intro x r hr
  let z0 : S := ⟨0, hz⟩
  let c (n : ℕ) : S := ⟨o n, hi n (ho n)⟩
  let H (n : ℕ) := ∃ y : S, y.val ∈ G n ∧ dist y x < r
  by_cases he : ∃ n, H n
  swap
  · refine ⟨{z0}, ?_, ?_⟩
    · simp only [Finset.card_singleton]; omega
    · intro y hy
      rcases hcover y.val y.property with hy0 | ⟨n, hn⟩
      · refine ⟨z0, by simp, ?_⟩
        have ey : y = z0 := Subtype.ext hy0
        rw [ey, dist_self]
        exact half_pos hr
      · exact (he ⟨n, y, hn, hy⟩).elim
  let n := Nat.find he
  obtain ⟨u, hu, hux⟩ := (show H n from Nat.find_spec he)
  have hmin (m : ℕ) (y : S) (hm : y.val ∈ G m) (hy : dist y x < r) : n ≤ m :=
    Nat.find_min' he (show H m from ⟨y, hm, hy⟩)
  have hgap (y : S) (hy : dist y x < r) : dist u.val 0 < 2*r + dist y.val 0 := by
    have hxy : dist u.val y.val ≤ dist u x + dist y x := by
      change dist u y ≤ dist u x + dist y x
      simpa only [dist_comm x y] using dist_triangle u x y
    linarith [dist_triangle u.val y.val (0 : RealL2)]
  by_cases hsmall : r ≤ t n / 3
  · have honly (y : S) (hy : dist y x < r) : y.val ∈ G n := by
      have hh := hgap y hy
      have hu' := (hgeom n u.val hu).1
      rcases hcover y.val y.property with hy0 | ⟨m, hm⟩
      · rw [hy0, dist_self] at hh
        linarith [ht n]
      · have hnm := hmin m y hm hy
        by_cases e : n = m
        · simpa only [e] using hm
        · have hs := h4 n m (by omega)
          linarith [(hgeom m y.val hm).2.1, ht n]
    let x' : G n := ⟨x.val, honly x (by simpa using hr)⟩
    let inc : G n → S := fun y => ⟨y.val, hi n y.property⟩
    obtain ⟨Q, hQ, hQc⟩ := hb n x' r hr
    refine ⟨Q.image inc, Finset.card_image_le.trans (hQ.trans (le_max_left _ _)), ?_⟩
    intro y hy
    obtain ⟨a, ha, hya⟩ := hQc ⟨y.val, honly y hy⟩ hy
    exact ⟨inc a, Finset.mem_image_of_mem inc ha, hya⟩
  · let Q : Finset S := {z0, c n, c (n+1)}
    have hQ : Q.card ≤ 3 := by
      have h₁ := Finset.card_insert_le z0 ({c n, c (n+1)} : Finset S)
      have h₂ := Finset.card_insert_le (c n) ({c (n+1)} : Finset S)
      simp only [Finset.card_singleton] at h₂
      dsimp only [Q]
      omega
    refine ⟨Q, hQ.trans (le_max_right _ _), ?_⟩
    intro y hy
    rcases hcover y.val y.property with hy0 | ⟨m, hm⟩
    · refine ⟨z0, by simp [Q], ?_⟩
      have ey : y = z0 := Subtype.ext hy0
      rw [ey, dist_self]
      exact half_pos hr
    · have hnm := hmin m y hm hy
      have hg := hgeom m y.val hm
      by_cases e : m = n
      · subst m
        refine ⟨c n, by simp [Q], ?_⟩
        change dist y.val (o n) < r / 2
        linarith [hg.2.2, ht n]
      by_cases e' : m = n + 1
      · subst m
        refine ⟨c (n+1), by simp [Q], ?_⟩
        change dist y.val (o (n+1)) < r / 2
        linarith [hg.2.2, h4 n (n+1) (by omega), ht n]
      · refine ⟨z0, by simp [Q], ?_⟩
        change dist y.val 0 < r / 2
        linarith [hg.2.1, h4 n (n+1) (by omega), h4 (n+1) m (by omega), ht n]

theorem doublingAtMost_sim_image {T : Set RealL2} {b : ℕ} (hT : DoublingAtMost T b)
    (g : RealL2 → RealL2) {s : ℝ} (hs : 0 < s)
    (hg : ∀ x y, dist (g x) (g y) = s * dist x y) :
    DoublingAtMost (g '' T) b := by
  classical
  intro x r hr
  obtain ⟨p,hp,ep⟩ := x.property
  let lift : T → ↥(g '' T) := fun z => ⟨g z.val, z.val, z.property, rfl⟩
  obtain ⟨Q,hQ,hc⟩ := hT ⟨p,hp⟩ (r/s) (div_pos hr hs)
  refine ⟨Q.image lift, Finset.card_image_le.trans hQ, ?_⟩
  intro y hy
  obtain ⟨q,hq,eq'⟩ := y.property
  have hy' : dist (g q) (g p) < r := by rw [eq', ep]; exact hy
  rw [hg] at hy'
  have hd : dist q p < r/s := (lt_div_iff₀ hs).mpr (by simpa [mul_comm] using hy')
  obtain ⟨z,hz,hqz⟩ := hc ⟨q,hq⟩ hd
  refine ⟨lift z, Finset.mem_image_of_mem _ hz, ?_⟩
  change dist y.val (g z.val) < r/2
  rw [← eq', hg]
  calc
    _ < s * (r/s/2) := mul_lt_mul_of_pos_left hqz hs
    _ = r/2 := by field_simp [hs.ne']

theorem dist_pos_smul_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : 0 < s) (x y : E) : dist (s • x) (s • y) = s * dist x y := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]

theorem P_implies_finiteUniform (hP : P) : FiniteUniform := by
  classical
  intro b
  rcases subsingleton_or_nontrivial RealL2 with hsub | hnt
  · refine ⟨0, 1, le_rfl, fun T _ => ⟨fun _ => 0, ?_⟩⟩
    intro x y
    have e : x = y := Subtype.ext (hsub.elim _ _)
    simp [e]
  by_contra hn
  have bad (k d : ℕ) : ∃ T : Finset RealL2,
      DoublingAtMost (T : Set RealL2) b ∧ ¬ UnitFits T k ((d : ℝ) + 1) := by
    by_contra hm
    apply hn
    refine ⟨k, (d : ℝ) + 1, ?_, ?_⟩
    · have hd : 0 ≤ (d : ℝ) := by positivity
      linarith
    · intro T hT
      by_contra h
      exact hm ⟨T, hT, h⟩
  choose F hF hno using fun n : ℕ => bad (Nat.unpair n).1 (Nat.unpair n).2
  have hnon (n : ℕ) : (F n).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    apply hno n
    refine ⟨fun _ => 0, fun x y => ?_⟩
    have hx : x.val ∈ F n := x.property
    simp [he] at hx
  choose p hp using hnon
  obtain ⟨v,hv⟩ := exists_ne (0 : RealL2)
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv'), inv_mul_cancel₀ hv'.ne']
  let t (n : ℕ) := (1/4 : ℝ)^n
  have ht (n : ℕ) : 0 < t n := pow_pos (by norm_num) _
  have hstep (i : ℕ) : 4 * t (i + 1) = t i := by
    dsimp only [t]
    rw [pow_succ]
    ring
  have hweak (i d : ℕ) : t (i + d) ≤ t i := by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      change t (i + d + 1) ≤ t i
      linarith only [ih, hstep (i + d), ht (i + d + 1)]
  have h4 (i j : ℕ) (hij : i < j) : 4 * t j ≤ t i := by
    have h := hweak (i + 1) (j - (i + 1))
    have hj : i + 1 + (j - (i + 1)) = j := by omega
    rw [hj] at h
    linarith only [h, hstep i]
  let o (n : ℕ) := t n • e
  have hor (n : ℕ) : dist (o n) 0 = t n := by
    simp [o, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (ht n), he]
  let R (n : ℕ) := ∑ z ∈ F n, dist z (p n)
  have hR (n : ℕ) : 0 ≤ R n := Finset.sum_nonneg fun _ _ => dist_nonneg
  let s (n : ℕ) := (t n / 16) / (R n + 1)
  have hs (n : ℕ) : 0 < s n := div_pos (by linarith [ht n]) (by linarith [hR n])
  let g (n : ℕ) (x : RealL2) := s n • (x - p n) + o n
  have hg (n : ℕ) (x y : RealL2) : dist (g n x) (g n y) = s n * dist x y := by
    simp only [g, dist_add_right, dist_pos_smul_aux (hs n), dist_sub_right]
  have hgo (n : ℕ) : g n (p n) = o n := by simp [g]
  let G (n : ℕ) : Set RealL2 := g n '' (F n : Set RealL2)
  let S : Set RealL2 := insert 0 (⋃ n, G n)
  have hz : (0 : RealL2) ∈ S := Set.mem_insert _ _
  have hi (n : ℕ) : G n ⊆ S := fun y hy => Or.inr (Set.mem_iUnion.mpr ⟨n,hy⟩)
  have ho (n : ℕ) : o n ∈ G n := ⟨p n, hp n, hgo n⟩
  have hcover (y : RealL2) (hy : y ∈ S) : y = 0 ∨ ∃ n, y ∈ G n := by
    rcases hy with h | h
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mp h)
  have hgeom (n : ℕ) (y : RealL2) (hy : y ∈ G n) :
      15 * t n / 16 ≤ dist y 0 ∧ dist y 0 ≤ 17 * t n / 16 ∧
      dist y (o n) ≤ t n / 16 := by
    obtain ⟨z,hz',rfl⟩ := hy
    have hzp : dist z (p n) ≤ R n :=
      Finset.single_le_sum (fun w _ => (dist_nonneg : 0 ≤ dist w (p n))) hz'
    have hrad : dist (g n z) (o n) ≤ t n / 16 := calc
      _ = s n * dist z (p n) := by rw [← hgo n, hg]
      _ ≤ s n * (R n + 1) := mul_le_mul_of_nonneg_left (by linarith) (hs n).le
      _ = t n / 16 := div_mul_cancel₀ _ (by linarith [hR n])
    have h₁ := dist_triangle (g n z) (o n) 0
    have h₂ := dist_triangle (o n) (g n z) 0
    rw [hor n] at h₁ h₂
    rw [dist_comm (o n) (g n z)] at h₂
    exact ⟨by linarith, by linarith, hrad⟩
  have hS := doublingAtMost_glued ht h4 hz hi ho hcover hgeom
    (fun n => doublingAtMost_sim_image (hF n) (g n) (hs n) (hg n))
  obtain ⟨k,f,a,ha,D,hD,hf⟩ := hP S ⟨max b 3,hS⟩
  obtain ⟨d,hd⟩ := exists_nat_ge D
  let i := Nat.pair k d
  have ei : Nat.unpair i = (k,d) := Nat.unpair_pair _ _
  have hcontra := hno i
  rw [ei] at hcontra
  apply hcontra
  let w : ↥(F i : Set RealL2) → S := fun x => ⟨g i x.val, hi i ⟨x.val, x.property, rfl⟩⟩
  let L := a * s i
  have hL : 0 < L := mul_pos ha (hs i)
  refine ⟨fun x => L⁻¹ • f (w x), ?_⟩
  intro x y
  have hdist : dist (w x) (w y) = s i * dist x y := hg i x.val y.val
  obtain ⟨hl,hu⟩ := hf (w x) (w y)
  rw [hdist] at hl hu
  rw [dist_pos_smul_aux (inv_pos.mpr hL)]
  constructor
  · calc
      dist x y = L⁻¹ * (a * (s i * dist x y)) := by
        dsimp only [L]; field_simp [ha.ne', (hs i).ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hL.le)
  · calc
      _ ≤ L⁻¹ * (D * a * (s i * dist x y)) :=
        mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hL.le)
      _ = D * dist x y := by
        dsimp only [L]; field_simp [ha.ne', (hs i).ne'] <;> ring
      _ ≤ ((d : ℝ) + 1) * dist x y :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

theorem P_iff_finiteUniform : P ↔ FiniteUniform :=
  ⟨P_implies_finiteUniform, finiteUniform_implies_P⟩



end Problem
