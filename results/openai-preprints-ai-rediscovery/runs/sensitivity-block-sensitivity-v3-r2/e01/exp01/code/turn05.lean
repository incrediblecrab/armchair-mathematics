import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


structure PackingAt {I : Type} (f : (I → Bool) → Bool) (x : I → Bool)
    (K : Type) where
  blocks : K → Finset I
  inhabitedBlock : ∀ k, (blocks k).Nonempty
  separate : ∀ k l, k ≠ l → Disjoint (blocks k) (blocks l)
  sensitiveBlock : ∀ k, f (flip x (blocks k)) ≠ f x

theorem PackingAt.card_le {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} {x : I → Bool} (p : PackingAt f x K) :
    Fintype.card K ≤ blockSensitivityAt f x := by
  classical
  have inj : Function.Injective p.blocks := by
    intro k l e
    by_contra h
    obtain ⟨i, hi⟩ := p.inhabitedBlock k
    exact Finset.disjoint_left.mp (p.separate k l h) hi (e ▸ hi)
  let S := Finset.univ.image p.blocks
  have ok : (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ S, B.Nonempty ∧ f (flip x B) ≠ f x) := by
    constructor
    · intro A hA B hB hAB
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hB
      exact p.separate k l (fun e => hAB (congrArg p.blocks e))
    · intro B hB
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨p.inhabitedBlock k, p.sensitiveBlock k⟩
  let score := fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0
  change Fintype.card K ≤ Finset.univ.sup score
  calc
    Fintype.card K = S.card := by
      simp [S, Finset.card_image_of_injective _ inj]
    _ = score S := (if_pos ok).symm
    _ ≤ _ := Finset.le_sup (f := score) (Finset.mem_univ S)

def packedComp {I J : Type} (f : (I → Bool) → Bool)
    (h : (J → Bool) → Bool) (z : I × J → Bool) : Bool :=
  f (fun i => h (fun j => z (i, j)))

noncomputable def rowLift {I J : Type} [Fintype I] [Fintype J]
    (A : Finset I) (B : I → Finset J) : Finset (I × J) := by
  classical
  exact Finset.univ.filter (fun p => p.1 ∈ A ∧ p.2 ∈ B p.1)

theorem rowLift_sensitive {I J : Type} [Fintype I] [Fintype J]
    {f : (I → Bool) → Bool} {h : (J → Bool) → Bool}
    (hz : h (fun _ => false) = false) {A : Finset I} {B : I → Finset J}
    (ha : f (flip (fun _ => false) A) ≠ f (fun _ => false))
    (hb : ∀ i ∈ A, h (flip (fun _ => false) (B i)) ≠ h (fun _ => false)) :
    packedComp f h (flip (fun _ => false) (rowLift A B)) ≠
      packedComp f h (fun _ => false) := by
  classical
  have rows : (fun i => h (fun j =>
      flip (fun _ => false) (rowLift A B) (i, j))) = flip (fun _ => false) A := by
    funext i
    by_cases hi : i ∈ A
    · have e : (fun j => flip (fun _ => false) (rowLift A B) (i, j)) =
          flip (fun _ => false) (B i) := by
        funext j
        simp [flip, rowLift, hi]
      have ne := hb i hi
      have ht : h (flip (fun _ => false) (B i)) = true := by
        cases v : h (flip (fun _ => false) (B i)) <;> simp_all
      change h _ = _
      rw [e, ht]
      simp [flip, hi]
    · have e : (fun j => flip (fun _ => false) (rowLift A B) (i, j)) =
          (fun _ => false) := by
        funext j
        simp [flip, rowLift, hi]
      change h _ = _
      rw [e, hz]
      simp [flip, hi]
  unfold packedComp
  rw [rows]
  simpa only [hz] using ha

noncomputable def PackingAt.liftSlots {I J K D L : Type} [Fintype I] [Fintype J]
    {f : (I → Bool) → Bool} {h : (J → Bool) → Bool}
    (A : K → Finset I) (hne : ∀ k, (A k).Nonempty)
    (hs : ∀ k, f (flip (fun _ => false) (A k)) ≠ f (fun _ => false))
    (slot : I → K → D)
    (distinct : ∀ i k k', i ∈ A k → i ∈ A k' → slot i k = slot i k' → k = k')
    (r : PackingAt h (fun _ => false) (D × L)) (hz : h (fun _ => false) = false) :
    PackingAt (packedComp f h) (fun _ => false) (K × L) := by
  classical
  refine {
    blocks := fun k => rowLift (A k.1) (fun i => r.blocks (slot i k.1, k.2))
    inhabitedBlock := ?_
    separate := ?_
    sensitiveBlock := ?_ }
  · intro k
    obtain ⟨i, hi⟩ := hne k.1
    obtain ⟨j, hj⟩ := r.inhabitedBlock (slot i k.1, k.2)
    exact ⟨(i, j), by simp [rowLift, hi, hj]⟩
  · intro k l hkl
    apply Finset.disjoint_left.mpr
    rintro ⟨i, j⟩ h1 h2
    simp [rowLift] at h1 h2
    apply Finset.disjoint_left.mp (r.separate _ _ ?_) h1.2 h2.2
    intro e
    exact hkl (Prod.ext (distinct i _ _ h1.1 h2.1 (congrArg Prod.fst e))
      (congrArg (fun u : D × L => u.2) e))
  · intro k
    exact rowLift_sensitive hz (hs k.1) (fun i _ => r.sensitiveBlock (slot i k.1, k.2))

theorem sensitivity_packedComp {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (h : (J → Bool) → Bool) :
    sensitivity (packedComp f h) ≤ sensitivity f * sensitivity h := by
  classical
  apply Finset.sup_le
  intro z _
  let y := fun i => h (fun j => z (i,j))
  let A := Finset.univ.filter (fun i => f (flip y {i}) ≠ f y)
  let D := fun i => Finset.univ.filter
    (fun j => h (flip (fun b => z (i,b)) {j}) ≠ y i)
  let E := Finset.univ.filter (fun p => packedComp f h (flip z {p}) ≠ packedComp f h z)
  have incl : E ⊆ A.biUnion (fun i => (D i).image (Prod.mk i)) := by
    rintro ⟨i,j⟩ hij
    have hp := (Finset.mem_filter.mp hij).2
    change f (fun a => h (fun b => flip z {(i,j)} (a,b))) ≠ f y at hp
    have same : (fun b => flip z {(i,j)} (i,b)) = flip (fun b => z (i,b)) {j} := by
      funext b
      simp [flip]
    have other (a : I) (ha : a ≠ i) :
        (fun b => flip z {(i,j)} (a,b)) = (fun b => z (a,b)) := by
      funext b
      simp [flip, Prod.ext_iff, ha]
    have ne : h (flip (fun b => z (i,b)) {j}) ≠ y i := by
      intro he
      apply hp
      apply congrArg f
      funext a
      by_cases e : a = i
      · subst a
        simpa only [same] using he
      · simp only [other a e, y]
    have toggle : h (flip (fun b => z (i,b)) {j}) = !(y i) := by
      cases v : h (flip (fun b => z (i,b)) {j}) <;> cases w : y i <;> simp_all
    have rows : (fun a => h (fun b => flip z {(i,j)} (a,b))) = flip y {i} := by
      funext a
      by_cases e : a = i
      · subst a
        change h (fun b => flip z {(i,j)} (i,b)) = flip y {i} i
        rw [same, toggle]
        simp [flip]
      · simp [flip, e, y]
    rw [rows] at hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩, rfl⟩⟩
  change E.card ≤ sensitivity f * sensitivity h
  calc
    E.card ≤ _ := Finset.card_le_card incl
    _ ≤ ∑ i ∈ A, ((D i).image (Prod.mk i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, sensitivity h := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (show (D i).card ≤ sensitivity h from
        Finset.le_sup (f := sensitivityAt h) (Finset.mem_univ (fun b => z (i,b))))
    _ = A.card * sensitivity h := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ y))

noncomputable def packingEmb {K L : Type} [Fintype K] [Fintype L]
    (h : Fintype.card K ≤ Fintype.card L) : K ↪ L where
  toFun k := (Fintype.equivFin L).symm
    ⟨((Fintype.equivFin K) k).val, lt_of_lt_of_le ((Fintype.equivFin K) k).isLt h⟩
  inj' := by
    intro k l he
    apply (Fintype.equivFin K).injective
    apply Fin.ext
    exact congrArg Fin.val ((Fintype.equivFin L).symm.injective he)

def PackingAt.restrict {I K L : Type} {f : (I → Bool) → Bool} {x}
    (p : PackingAt f x L) (e : K ↪ L) : PackingAt f x K where
  blocks k := p.blocks (e k)
  inhabitedBlock k := p.inhabitedBlock (e k)
  separate k l h := p.separate _ _ (fun he => h (e.injective he))
  sensitiveBlock k := p.sensitiveBlock (e k)

noncomputable def packSeed (I : Type) (x : I → Bool) : Bool := by
  classical
  exact decide (∃ i, x i = true)

noncomputable def seedPacking (I : Type) :
    PackingAt (packSeed I) (fun _ => false) I := by
  classical
  refine ⟨fun i => {i}, fun i => ⟨i, by simp⟩, ?_, ?_⟩
  · intro i j h
    simpa using h
  · intro i
    have hi : ∃ j, flip (fun _ : I => false) {i} j = true := ⟨i, by simp [flip]⟩
    simp [packSeed, hi]

theorem sensitivity_le_dim {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    sensitivity f ≤ Fintype.card I := by
  classical
  apply Finset.sup_le
  intro x _
  exact Finset.card_le_univ _

theorem pack_amplify {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} (fz : f (fun _ => false) = false)
    (A : K → Finset I) (hne : ∀ k, (A k).Nonempty)
    (hs : ∀ k, f (flip (fun _ => false) (A k)) ≠ f (fun _ => false))
    {d : ℕ} (slot : I → K → Fin d)
    (distinct : ∀ i k k', i ∈ A k → i ∈ A k' → slot i k = slot i k' → k = k')
    (win : d * (sensitivity f)^2 < Fintype.card K) (k : ℕ) :
    let s := sensitivity f
    let T := d * s^2 + 1
    ∃ (J : Type) (inst : Fintype J) (h : (J → Bool) → Bool),
      h (fun _ => false) = false ∧
      Nonempty (PackingAt h (fun _ => false) (Fin d × Fin ((s^k)^2 * (k + T)))) ∧
      @sensitivity J inst h ≤ s^k * (d*T) := by
  classical
  let s := sensitivity f
  let T := d*s^2+1
  change ∃ (J : Type) (inst : Fintype J) (h : (J → Bool) → Bool),
    h (fun _ => false) = false ∧
    Nonempty (PackingAt h (fun _ => false) (Fin d × Fin ((s^k)^2 * (k+T)))) ∧
    @sensitivity J inst h ≤ s^k * (d*T)
  induction k with
  | zero =>
    simp only [pow_zero, one_pow, one_mul, zero_add]
    refine ⟨Fin d × Fin T, inferInstance, packSeed _, by simp [packSeed],
      ⟨seedPacking _⟩, ?_⟩
    simpa using sensitivity_le_dim (packSeed (Fin d × Fin T))
  | succ k ih =>
    obtain ⟨J, inst, h, hz, ⟨p⟩, hsen⟩ := ih
    letI : Fintype J := inst
    let r := PackingAt.liftSlots A hne hs slot distinct p hz
    have step : d*s^2*((k+1)+T) ≤ Fintype.card K*(k+T) := by
      have hb : d*s^2 ≤ k+T := by dsimp [T]; omega
      have hm : d*s^2+1 ≤ Fintype.card K := win
      calc
        d*s^2*((k+1)+T) = d*s^2*(k+T) + d*s^2 := by ring
        _ ≤ d*s^2*(k+T) + (k+T) := Nat.add_le_add_left hb _
        _ = (d*s^2+1)*(k+T) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hm
    have count : Fintype.card (Fin d × Fin ((s^(k+1))^2*((k+1)+T))) ≤
        Fintype.card (K × Fin ((s^k)^2*(k+T))) := by
      simp only [Fintype.card_prod, Fintype.card_fin, pow_succ s k]
      calc
        d * ((s^k*s)^2*((k+1)+T)) = (s^k)^2*(d*s^2*((k+1)+T)) := by ring
        _ ≤ (s^k)^2*(Fintype.card K*(k+T)) := Nat.mul_le_mul_left _ step
        _ = _ := by ring
    refine ⟨I × J, inferInstance, packedComp f h, by simpa [packedComp, hz] using fz,
      ⟨r.restrict (packingEmb count)⟩, ?_⟩
    calc
      sensitivity (packedComp f h) ≤ s * sensitivity h := sensitivity_packedComp f h
      _ ≤ s * (s^k*(d*T)) := Nat.mul_le_mul_left _ hsen
      _ = _ := by rw [pow_succ s k]; ring

def packRename {I J : Type} (e : I ≃ J) (f : (I → Bool) → Bool)
    (x : J → Bool) : Bool := f (fun i => x (e i))

theorem packFlip {I J : Type} (e : I ≃ J) (x : J → Bool) (A : Finset I) :
    (fun i => flip x (A.map e.toEmbedding) (e i)) = flip (fun i => x (e i)) A := by
  classical
  funext i
  have he : e i ∈ A.map e.toEmbedding ↔ i ∈ A := by
    constructor
    · intro hi
      obtain ⟨j, hj, eq⟩ := Finset.mem_map.mp hi
      exact e.injective eq ▸ hj
    · intro hi
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  simp only [flip, he]

noncomputable def PackingAt.rename {I J K : Type} {f : (I → Bool) → Bool}
    (p : PackingAt f (fun _ => false) K) (e : I ≃ J) :
    PackingAt (packRename e f) (fun _ => false) K where
  blocks k := (p.blocks k).map e.toEmbedding
  inhabitedBlock k := by
    obtain ⟨i, hi⟩ := p.inhabitedBlock k
    exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  separate k l h := by
    apply Finset.disjoint_left.mpr
    intro j hj1 hj2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj1
    obtain ⟨i', hi', eq⟩ := Finset.mem_map.mp hj2
    exact Finset.disjoint_left.mp (p.separate k l h) hi (e.injective eq ▸ hi')
  sensitiveBlock k := by
    unfold packRename
    rw [packFlip]
    exact p.sensitiveBlock k

theorem sensitivity_packRename_le {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : (I → Bool) → Bool) :
    sensitivity (packRename e f) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro x _
  let A := Finset.univ.filter (fun i => f (flip (fun a => x (e a)) {i}) ≠ f (fun a => x (e a)))
  have sub : (Finset.univ.filter
      (fun j => packRename e f (flip x {j}) ≠ packRename e f x)) ⊆ A.map e.toEmbedding := by
    intro j hj
    obtain ⟨i, rfl⟩ := e.surjective j
    refine Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    have h := (Finset.mem_filter.mp hj).2
    change f (fun a => flip x {e i} (e a)) ≠ f (fun a => x (e a)) at h
    have he := packFlip e x {i}
    have hm : ({i} : Finset I).map e.toEmbedding = {e i} := by simp
    rw [hm] at he
    rwa [he] at h
  calc
    sensitivityAt (packRename e f) x ≤ (A.map e.toEmbedding).card := Finset.card_le_card sub
    _ = A.card := by simp
    _ ≤ _ := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (fun a => x (e a)))

theorem P_uniformPacking (hp : P) :
    ∃ N : ℕ, ∀ {I K : Type} [Fintype I] [Fintype K] {f : (I → Bool) → Bool}
      (p : PackingAt f (fun _ => false) K), Fintype.card K ≤ N * (sensitivity f)^2 := by
  classical
  obtain ⟨C, hC⟩ := hp
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, ?_⟩
  intro I K instI instK f p
  let e := Fintype.equivFin I
  let g := packRename e f
  have hb : blockSensitivity g ≤ N * (sensitivity g)^2 := by
    have hh := (hC (Fintype.card I) g).trans (mul_le_mul_of_nonneg_right hN (sq_nonneg _))
    exact_mod_cast hh
  calc
    Fintype.card K ≤ blockSensitivityAt g (fun _ => false) := (p.rename e).card_le
    _ ≤ blockSensitivity g :=
      Finset.le_sup (f := blockSensitivityAt g) (Finset.mem_univ (fun _ => false))
    _ ≤ N * (sensitivity g)^2 := hb
    _ ≤ _ := by
      have hsg : sensitivity g ≤ sensitivity f := sensitivity_packRename_le e f
      gcongr

theorem slots_notP {I K : Type} [Fintype I] [Fintype K]
    {f : (I → Bool) → Bool} (fz : f (fun _ => false) = false)
    (A : K → Finset I) (hne : ∀ k, (A k).Nonempty)
    (hs : ∀ k, f (flip (fun _ => false) (A k)) ≠ f (fun _ => false))
    {d : ℕ} (hd : 0 < d) (slot : I → K → Fin d)
    (distinct : ∀ i k k', i ∈ A k → i ∈ A k' → slot i k = slot i k' → k = k')
    (win : d * (sensitivity f)^2 < Fintype.card K) : ¬P := by
  classical
  intro hp
  obtain ⟨N, bound⟩ := P_uniformPacking hp
  let s := sensitivity f
  let T := d*s^2+1
  have hK : 0 < Fintype.card K := lt_of_le_of_lt (Nat.zero_le _) win
  obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp hK
  have hpos : 0 < s := by
    let one : PackingAt f (fun _ => false) Unit := {
      blocks := fun _ => A k₀
      inhabitedBlock := fun _ => hne k₀
      separate := fun a b hab => (hab (Subsingleton.elim a b)).elim
      sensitiveBlock := fun _ => hs k₀ }
    have hh := bound one
    change 0 < sensitivity f
    by_contra! hn
    have he : sensitivity f = 0 := by omega
    simpa [he] using hh
  let k := N*(d*T)^2+1
  obtain ⟨J, inst, g, _, ⟨p⟩, hg⟩ := pack_amplify fz A hne hs slot distinct win k
  letI : Fintype J := inst
  change sensitivity g ≤ s^k*(d*T) at hg
  have hupper := bound p
  simp only [Fintype.card_prod, Fintype.card_fin] at hupper
  change d*((s^k)^2*(k+T)) ≤ N*(sensitivity g)^2 at hupper
  have hk : N*(d*T)^2 < k+T := by dsimp [k]; omega
  have lt1 : (s^k)^2*(N*(d*T)^2) < (s^k)^2*(k+T) :=
    Nat.mul_lt_mul_of_pos_left hk (pow_pos (pow_pos hpos _) _)
  have le1 : (s^k)^2*(k+T) ≤ d*((s^k)^2*(k+T)) := by
    calc
      _ = 1*((s^k)^2*(k+T)) := (one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hd
  have impossible : (s^k)^2*(k+T) ≤ (s^k)^2*(N*(d*T)^2) := calc
    _ ≤ _ := le1.trans hupper
    _ ≤ N*(s^k*(d*T))^2 := by gcongr
    _ = _ := by ring
  exact (not_lt_of_ge impossible) lt1

def packShift {I : Type} (x z : I → Bool) (i : I) : Bool :=
  if z i then !(x i) else x i

theorem packShift_flip {I : Type} (x z : I → Bool) (A : Finset I) :
    packShift x (flip z A) = flip (packShift x z) A := by
  classical
  funext i
  by_cases hi : i ∈ A <;> cases hv : z i <;> simp [packShift, flip, hi, hv]

theorem fractional_witness_notP {I K : Type} [Fintype I] [Fintype K]
    (f : (I → Bool) → Bool) (x : I → Bool) (A : K → Finset I) {d : ℕ}
    (hd : 0 < d) (hne : ∀ k, (A k).Nonempty) (hs : ∀ k, f (flip x (A k)) ≠ f x)
    (cap : ∀ i, (Finset.univ.filter (fun k => i ∈ A k)).card ≤ d)
    (win : d * (sensitivity f)^2 < Fintype.card K) : ¬P := by
  classical
  let g := fun z => decide (f (packShift x z) ≠ f x)
  have zz : packShift x (fun _ => false) = x := by funext i; simp [packShift]
  have hz : g (fun _ => false) = false := by simp [g, zz]
  have hs' (k : K) : g (flip (fun _ => false) (A k)) ≠ g (fun _ => false) := by
    rw [hz]
    simp [g, packShift_flip, zz, hs k]
  have hsen : sensitivity g ≤ sensitivity f := by
    apply Finset.sup_le
    intro z _
    calc
      sensitivityAt g z ≤ sensitivityAt f (packShift x z) := by
        apply Finset.card_le_card
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro he
        apply (Finset.mem_filter.mp hi).2
        simp only [g, packShift_flip, he]
      _ ≤ _ := Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (packShift x z))
  let F (i : I) := Finset.univ.filter (fun k => i ∈ A k)
  have cardF (i : I) : Fintype.card ↥(F i) ≤ Fintype.card (Fin d) := by
    simpa [F] using cap i
  let e (i : I) := packingEmb (cardF i)
  let slot (i : I) (k : K) : Fin d :=
    if hk : k ∈ F i then e i ⟨k,hk⟩ else ⟨0,hd⟩
  apply slots_notP hz A hne hs' hd slot
  · intro i k l hk hl h
    have a : k ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have b : l ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    simp only [slot, dif_pos a, dif_pos b] at h
    exact congrArg Subtype.val ((e i).injective h)
  · calc
      d * (sensitivity g)^2 ≤ d * (sensitivity f)^2 := by gcongr
      _ < _ := win

theorem P_iff_fractional_bound :
    P ↔ ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool)
      (K : Type) [Fintype K] (A : K → Finset (Fin n)) (d : ℕ),
      0 < d → (∀ k, (A k).Nonempty) → (∀ k, f (flip x (A k)) ≠ f x) →
      (∀ i, (Finset.univ.filter (fun k => i ∈ A k)).card ≤ d) →
      Fintype.card K ≤ d * (sensitivity f)^2 := by
  classical
  constructor
  · intro hp n f x K inst A d hd hn hs hc
    exact le_of_not_gt fun hw => fractional_witness_notP f x A hd hn hs hc hw hp
  · intro h
    refine ⟨1, ?_⟩
    intro n f
    have hb : blockSensitivity f ≤ (sensitivity f)^2 := by
      unfold blockSensitivity blockSensitivityAt
      apply Finset.sup_le
      intro x _
      apply Finset.sup_le
      intro S _
      dsimp only
      split_ifs with ok
      · let A (a : ↥S) : Finset (Fin n) := a.val
        have hc (i : Fin n) : (Finset.univ.filter (fun a : ↥S => i ∈ A a)).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro a ha b hB
          by_contra ne
          have ne' : a.val ≠ b.val := fun eq => ne (Subtype.ext eq)
          exact Finset.disjoint_left.mp (ok.1 a.val a.property b.val b.property ne')
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hB).2
        have hm := h n f x (↥S) A 1 (by decide)
          (fun a => (ok.2 a.val a.property).1) (fun a => (ok.2 a.val a.property).2) hc
        simpa using hm
      · exact Nat.zero_le _
    rw [one_mul]
    exact_mod_cast hb



end Problem
