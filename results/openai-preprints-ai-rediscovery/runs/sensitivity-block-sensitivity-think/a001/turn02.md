```lean
open scoped Classical BigOperators

private structure CpPack {I : Type} (f : (I → Bool) → Bool)
    (x : I → Bool) (L : Type) where
  A : L → Finset I
  changed : ∀ a, f (flip x (A a)) ≠ f x
  uniqueAt : ∀ {a b : L} {i : I}, i ∈ A a → i ∈ A b → a = b

private def cpRelabel {I L M : Type} {f : (I → Bool) → Bool} {x : I → Bool}
    (p : CpPack f x L) (e : M ↪ L) : CpPack f x M where
  A a := p.A (e a)
  changed a := p.changed (e a)
  uniqueAt ha hb := e.injective (p.uniqueAt ha hb)

private noncomputable def cpEmb {U V : Type} [Fintype U] [Fintype V]
    (h : Fintype.card U ≤ Fintype.card V) : U ↪ V :=
  let e : Fin (Fintype.card U) ↪ Fin (Fintype.card V) :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩, by
      intro i j he
      have hv := congrArg (fun z : Fin (Fintype.card V) => z.val) he
      exact Fin.ext hv⟩
  ((Fintype.equivFin U).toEmbedding.trans e).trans (Fintype.equivFin V).symm.toEmbedding

private theorem cpPack_le {I L : Type} [Fintype I] [Fintype L]
    {f : (I → Bool) → Bool} {x : I → Bool} (p : CpPack f x L) :
    Fintype.card L ≤ blockSensitivity f := by
  classical
  have hn (a : L) : (p.A a).Nonempty := by
    by_contra ha
    apply p.changed a
    apply congrArg f
    funext i
    have hi : i ∉ p.A a := fun h => ha ⟨i, h⟩
    simp [flip, hi]
  have hinj : Function.Injective p.A := by
    intro a b he
    obtain ⟨i, hi⟩ := hn a
    exact p.uniqueAt hi (by rwa [← he])
  let S := Finset.univ.image p.A
  have hc : S.card = Fintype.card L := by
    change (Finset.univ.image p.A).card = _
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have good : (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ f (flip x B) ≠ f x) := by
    constructor
    · intro A hA B hB hab
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.disjoint_left.mpr fun _ ia ib =>
        hab (congrArg p.A (p.uniqueAt ia ib))
    · intro B hB
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨hn b, p.changed b⟩
  calc
    Fintype.card L = S.card := hc.symm
    _ ≤ blockSensitivityAt f x := by
      unfold blockSensitivityAt
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ S))
      rw [if_pos good]
    _ ≤ blockSensitivity f := Finset.le_sup (Finset.mem_univ x)

private def CpPossible (b t : ℕ) : Prop :=
  ∃ (I : Type) (inst : Fintype I) (g : (I → Bool) → Bool) (x : I → Bool),
    @sensitivity I inst g ≤ t ∧ Nonempty (CpPack g x (Fin b))

private theorem cpNatBound (hp : P) :
    ∃ K : ℕ, ∀ b t, CpPossible b t → b ≤ K * t ^ 2 := by
  classical
  obtain ⟨C, hC⟩ := hp
  obtain ⟨K, hK⟩ := exists_nat_gt C
  refine ⟨K, ?_⟩
  rintro b t ⟨I, inst, g, x, ht, ⟨p⟩⟩
  letI : Fintype I := inst
  let e := Fintype.equivFin I
  let G (z : Fin (Fintype.card I) → Bool) := g (fun i => z (e i))
  let X (j : Fin (Fintype.card I)) := x (e.symm j)
  let F (a : Fin b) : Finset (Fin (Fintype.card I)) :=
    Finset.univ.filter fun j => e.symm j ∈ p.A a
  let q : CpPack G X (Fin b) := {
    A := F
    changed := by
      intro a
      have hu : (fun i => flip X (F a) (e i)) = flip x (p.A a) := by
        funext i
        simp [flip, X, F]
      have hx : (fun i => X (e i)) = x := by
        funext i
        simp [X]
      change g (fun i => flip X (F a) (e i)) ≠ g (fun i => X (e i))
      rw [hu, hx]
      exact p.changed a
    uniqueAt := by
      intro a b j ha hb
      exact p.uniqueAt (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 }
  have hs : sensitivity G ≤ sensitivity g := by
    unfold sensitivity
    apply Finset.sup_le
    intro z _
    let v (i : I) := z (e i)
    let T := Finset.univ.filter fun i => g (flip v {i}) ≠ g v
    have hin : (Finset.univ.filter fun j => G (flip z {j}) ≠ G z) ⊆
        T.map e.toEmbedding := by
      intro j hj
      obtain ⟨i, rfl⟩ := e.surjective j
      refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
      have hu : (fun k => flip z {e i} (e k)) = flip v {i} := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [flip, v]
        · have hk' : e k ≠ e i := fun h => hk (e.injective h)
          simp [flip, v, hk, hk']
      have hj' : g (fun k => flip z {e i} (e k)) ≠ g v := (Finset.mem_filter.mp hj).2
      rw [hu] at hj'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩
    calc
      sensitivityAt G z ≤ (T.map e.toEmbedding).card := Finset.card_le_card hin
      _ = sensitivityAt g v := by simp [T, sensitivityAt]
      _ ≤ sensitivity g := Finset.le_sup (Finset.mem_univ v)
  have hb : b ≤ blockSensitivity G := by simpa using cpPack_le q
  have hr : (b : ℝ) ≤ (K : ℝ) * (sensitivity G : ℝ) ^ 2 := by
    calc
      (b : ℝ) ≤ (blockSensitivity G : ℝ) := by exact_mod_cast hb
      _ ≤ C * (sensitivity G : ℝ) ^ 2 := hC _ G
      _ ≤ _ := mul_le_mul_of_nonneg_right hK.le (sq_nonneg _)
  calc
    b ≤ K * sensitivity G ^ 2 := by exact_mod_cast hr
    _ ≤ K * t ^ 2 := by gcongr <;> exact hs.trans ht

private def cpEnc (a b c : Bool) : Bool := if b = c then a else !a

private theorem cpEnc_ne (a b b' c : Bool) (h : b ≠ b') :
    cpEnc a b c = !(cpEnc a b' c) := by
  cases b <;> cases b' <;> cases c <;> simp_all [cpEnc]

private def cpRows {I J : Type} (x : I → Bool) (g : (J → Bool) → Bool)
    (y : J → Bool) (u : I × J → Bool) (i : I) : Bool :=
  cpEnc (x i) (g (fun j => u (i, j))) (g y)

private theorem cpSlice {I J : Type} (u : I × J → Bool) (i : I) (j : J) (a : I) :
    (fun k => flip u {(i, j)} (a, k)) =
      (if a = i then flip (fun k => u (a, k)) {j} else fun k => u (a, k)) := by
  classical
  by_cases h : a = i
  · subst a
    rw [if_pos rfl]
    funext k
    simp [flip]
  · rw [if_neg h]
    funext k
    simp [flip, h]

private theorem cpSense {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (x : I → Bool) (g : (J → Bool) → Bool) (y : J → Bool) :
    sensitivity (fun u => f (cpRows x g y u)) ≤ sensitivity f * sensitivity g := by
  classical
  unfold sensitivity
  apply Finset.sup_le
  intro u _
  let r (i : I) (j : J) := u (i, j)
  let v := cpRows x g y u
  let S := Finset.univ.filter fun i => f (flip v {i}) ≠ f v
  let T (i : I) := Finset.univ.filter fun j => g (flip (r i) {j}) ≠ g (r i)
  have proj (i : I) (j : J) : cpRows x g y (flip u {(i, j)}) =
      if g (flip (r i) {j}) = g (r i) then v else flip v {i} := by
    by_cases he : g (flip (r i) {j}) = g (r i)
    · rw [if_pos he]
      funext a
      change cpEnc (x a) (g (fun k => flip u {(i, j)} (a, k))) (g y) =
        cpEnc (x a) (g (fun k => u (a, k))) (g y)
      rw [cpSlice]
      by_cases ha : a = i
      · subst a
        rw [if_pos rfl]
        exact congrArg (fun b => cpEnc (x i) b (g y)) he
      · simp only [if_neg ha]
    · rw [if_neg he]
      funext a
      change cpEnc (x a) (g (fun k => flip u {(i, j)} (a, k))) (g y) = flip v {i} a
      rw [cpSlice]
      by_cases ha : a = i
      · subst a
        rw [if_pos rfl, show flip v {i} i = !(v i) by simp [flip]]
        exact cpEnc_ne _ _ _ _ he
      · simp [ha, flip, v, cpRows]
  have hin : (Finset.univ.filter fun p : I × J =>
      f (cpRows x g y (flip u {p})) ≠ f v) ⊆
      S.biUnion (fun i => (T i).image (Prod.mk i)) := by
    rintro ⟨i, j⟩ hp
    have hh := (Finset.mem_filter.mp hp).2
    change f (cpRows x g y (flip u {(i, j)})) ≠ f v at hh
    rw [proj] at hh
    by_cases he : g (flip (r i) {j}) = g (r i)
    · simp [he] at hh
    · rw [if_neg he] at hh
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩⟩
  calc
    sensitivityAt (fun z => f (cpRows x g y z)) u ≤
        (S.biUnion (fun i => (T i).image (Prod.mk i))).card := Finset.card_le_card hin
    _ ≤ ∑ i ∈ S, ((T i).image (Prod.mk i)).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans
        (show sensitivityAt g (r i) ≤ sensitivity g from Finset.le_sup (Finset.mem_univ _))
    _ = S.card * sensitivity g := by simp
    _ ≤ sensitivity f * sensitivity g := Nat.mul_le_mul_right _
      (show sensitivityAt f v ≤ sensitivity f from Finset.le_sup (Finset.mem_univ v))

private theorem cpStep {I L : Type} [Fintype I] [Fintype L]
    (f : (I → Bool) → Bool) (x : I → Bool) (A : L → Finset I)
    (hA : ∀ a, f (flip x (A a)) ≠ f x) {d : ℕ}
    (slot : ∀ i, {a : L // i ∈ A a} ↪ Fin d)
    {t b v : ℕ} (h : CpPossible (d * t) v) (hb : b ≤ t * Fintype.card L) :
    CpPossible b (v * sensitivity f) := by
  classical
  obtain ⟨J, inst, g, y, hg, ⟨p⟩⟩ := h
  letI : Fintype J := inst
  let p' : CpPack g y (Fin t × Fin d) := cpRelabel p (cpEmb (by simp [Nat.mul_comm]))
  let sel (w : Fin t × L) (i : I) : Finset J :=
    if hi : i ∈ A w.2 then p'.A (w.1, slot i ⟨w.2, hi⟩) else ∅
  let U (w : Fin t × L) : Finset (I × J) := Finset.univ.filter fun q => q.2 ∈ sel w q.1
  let z (q : I × J) := y q.2
  have h0 : cpRows x g y z = x := by funext i; simp [cpRows, cpEnc, z]
  have hslice (w : Fin t × L) (i : I) :
      (fun j => flip z (U w) (i, j)) = flip y (sel w i) := by
    funext j
    simp [flip, U, z]
  have hflip (w : Fin t × L) : cpRows x g y (flip z (U w)) = flip x (A w.2) := by
    funext i
    change cpEnc (x i) (g (fun j => flip z (U w) (i, j))) (g y) = _
    rw [hslice]
    by_cases hi : i ∈ A w.2
    · simp only [sel, dif_pos hi]
      rw [cpEnc, if_neg (p'.changed _)]
      simp [flip, hi]
    · have hnil : flip y (∅ : Finset J) = y := by
        funext j
        simp [flip]
      simp [sel, hi, hnil, flip, cpEnc]
  let q : CpPack (fun u => f (cpRows x g y u)) z (Fin t × L) := {
    A := U
    changed := by
      intro w
      change f (cpRows x g y (flip z (U w))) ≠ f (cpRows x g y z)
      rw [hflip, h0]
      exact hA _
    uniqueAt := by
      intro a b j ha hb'
      have ha' : j.2 ∈ sel a j.1 := (Finset.mem_filter.mp ha).2
      have hb'' : j.2 ∈ sel b j.1 := (Finset.mem_filter.mp hb').2
      have ha0 : j.1 ∈ A a.2 := by
        by_contra hno
        simpa [sel, hno] using ha'
      have hb0 : j.1 ∈ A b.2 := by
        by_contra hno
        simpa [sel, hno] using hb''
      simp only [sel, dif_pos ha0] at ha'
      simp only [sel, dif_pos hb0] at hb''
      have he := p'.uniqueAt ha' hb''
      have hs := (slot j.1).injective (congrArg (fun z : Fin t × Fin d => z.2) he)
      have hf := congrArg (fun z : Fin t × Fin d => z.1) he
      have hv := congrArg (fun z : {a : L // j.1 ∈ A a} => z.val) hs
      exact Prod.ext hf hv }
  refine ⟨I × J, inferInstance, (fun u => f (cpRows x g y u)), z, ?_,
    ⟨cpRelabel q (cpEmb ?_)⟩⟩
  · exact (cpSense f x g y).trans
      (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (sensitivity f) hg)
  · simpa using hb

private theorem cpSeed (t : ℕ) : CpPossible t t := by
  classical
  let x : Fin t → Bool := fun _ => false
  let g (z : Fin t → Bool) : Bool := decide (∃ i, z i = true)
  let p : CpPack g x (Fin t) := {
    A := fun i => {i}
    changed := by
      intro i
      have hh : ∃ j, flip x {i} j = true := ⟨i, by simp [flip, x]⟩
      have h0 : ¬ ∃ j, x j = true := by simp [x]
      simp [g, hh, h0]
    uniqueAt := by
      intro a b i ha hb
      exact (Finset.mem_singleton.mp ha).symm.trans (Finset.mem_singleton.mp hb) }
  refine ⟨Fin t, inferInstance, g, x, ?_, ⟨p⟩⟩
  unfold sensitivity
  apply Finset.sup_le
  intro z _
  calc
    sensitivityAt g z ≤ (Finset.univ : Finset (Fin t)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = t := by simp

-- Each label has weight 1/d; repeated labels on the same block are allowed.
theorem P_iff_boundedCongestion :
    P ↔ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
      (L : Type) [Fintype L] (A : L → Finset (Fin n)) (d : ℕ), 0 < d →
      (∀ a, f (flip x (A a)) ≠ f x) →
      (∀ i, Fintype.card {a : L // i ∈ A a} ≤ d) →
      Fintype.card L ≤ d * sensitivity f ^ 2 := by
  classical
  constructor
  · intro hp n f x L inst A d hd hA hload
    obtain ⟨K, hK⟩ := cpNatBound hp
    let m := Fintype.card L
    let s := sensitivity f
    let q := s ^ 2
    let slot (i : Fin n) : {a : L // i ∈ A a} ↪ Fin d :=
      cpEmb (by simpa using hload i)
    change m ≤ d * q
    by_contra! hbad
    have step {t b v : ℕ} (hw : CpPossible (d * t) v) (hc : b ≤ t * m) :
        CpPossible b (v * s) := cpStep f x A hA slot hw hc
    have hs : 0 < s := by
      by_contra! hz
      have hw : CpPossible m (d * s) :=
        step (t := 1) (by simpa using cpSeed d) (by simp)
      have hh := hK _ _ hw
      have he : s = 0 := by omega
      have hm : m = 0 := by simpa [he] using hh
      omega
    let T := d * q + 1
    have hw (k : ℕ) : CpPossible (d * (q ^ k * (T + k))) (d * T * s ^ k) := by
      induction k with
      | zero => simpa using cpSeed (d * T)
      | succ k ih =>
        have hinc : d * q * (T + k + 1) ≤ m * (T + k) := by
          calc
            _ = d * q * (T + k) + d * q := by ring
            _ ≤ d * q * (T + k) + (T + k) :=
              Nat.add_le_add_left (by dsimp only [T]; omega) _
            _ = (d * q + 1) * (T + k) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        have hc : d * (q ^ (k + 1) * (T + (k + 1))) ≤ q ^ k * (T + k) * m := by
          calc
            _ = q ^ k * (d * q * (T + k + 1)) := by rw [pow_succ]; ring
            _ ≤ q ^ k * (m * (T + k)) := Nat.mul_le_mul_left _ hinc
            _ = _ := by ring
        simpa only [pow_succ s, Nat.mul_assoc] using step ih hc
    let k := K * (d * T) ^ 2 + 1
    have he : q ^ k = (s ^ k) ^ 2 := by
      change (s ^ 2) ^ k = (s ^ k) ^ 2
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    have hi : (s ^ k) ^ 2 * (d * (T + k)) ≤ (s ^ k) ^ 2 * (K * (d * T) ^ 2) := by
      calc
        _ = d * (q ^ k * (T + k)) := by rw [he]; ring
        _ ≤ K * (d * T * s ^ k) ^ 2 := hK _ _ (hw k)
        _ = _ := by ring
    have hlarge : K * (d * T) ^ 2 < d * (T + k) := by
      have h1 : T + k ≤ d * (T + k) := by
        simpa using Nat.mul_le_mul_right (T + k) (show 1 ≤ d from hd)
      dsimp only [k] at h1 ⊢
      omega
    exact (not_lt_of_ge hi) (Nat.mul_lt_mul_of_pos_left hlarge (by positivity))
  · intro H
    refine ⟨1, ?_⟩
    intro n f
    have hb : blockSensitivity f ≤ sensitivity f ^ 2 := by
      unfold blockSensitivity
      apply Finset.sup_le
      intro x _
      unfold blockSensitivityAt
      apply Finset.sup_le
      intro U _
      split_ifs with hU
      · let L := ↥U
        have hc (i : Fin n) : Fintype.card {a : L // i ∈ a.val} ≤ 1 := by
          let e : {a : L // i ∈ a.val} → Unit := fun _ => ()
          have hin : Function.Injective e := by
            intro a b _
            apply Subtype.ext
            apply Subtype.ext
            by_contra hne
            exact Finset.disjoint_left.mp
              (hU.1 a.val.val a.val.property b.val.val b.val.property hne)
              a.property b.property
          simpa using Fintype.card_le_of_injective e hin
        have hh := H n f x L (fun a => a.val) 1 (by decide)
          (fun a => (hU.2 _ a.property).2) hc
        simpa [L] using hh
      · exact Nat.zero_le _
    simpa only [one_mul] using
      (show (blockSensitivity f : ℝ) ≤ (sensitivity f : ℝ) ^ 2 by exact_mod_cast hb)
```
