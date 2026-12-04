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


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

-- from e08/library/l00
namespace MixedCharge

theorem mixed_dimension (h m D G : ℤ)
    (hh : 0 ≤ h) (hh2 : h ≤ 2)
    (hp : 2*m ≤ D+6*h) (hg : h*m ≤ G+3*h)
    (hc : m*(2*D+G) ≤ 3*m^2 + 8*D + 3*G) : m+2*h ≤ 18 := by
  by_contra! hbig
  have hm : 15 ≤ m := by omega
  have h₁ := mul_nonneg (show 0 ≤ 2*m-8 by omega) (show 0 ≤ D+6*h-2*m by omega)
  have h₂ := mul_nonneg (show 0 ≤ m-3 by omega) (show 0 ≤ G+3*h-h*m by omega)
  interval_cases h
  · nlinarith only [hc, h₁, h₂, mul_pos (show 0 < m by omega) (show 0 < m-16 by omega)]
  · nlinarith only [hc, h₁, h₂, mul_nonneg (show 0 ≤ m by omega) (show 0 ≤ m-17 by omega)]
  · nlinarith only [hc, h₁, h₂, sq_nonneg (m-15), hm]

end MixedCharge

-- from e09/library/l00
namespace SpectralPacking

noncomputable def step {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (v : (I → Bool) → ℝ) (x : I → Bool) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => f (flip x {i}) ≠ f x), v (flip x {i})

theorem step_domination {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    {v w : (I → Bool) → ℝ} {a : ℝ} (h : ∀ y, v y ≤ a * w y) (x : I → Bool) :
    step f v x ≤ a * step f w x := by
  classical
  unfold step
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => h _

theorem step_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    step f (fun _ => 1) x = (sensitivityAt f x : ℝ) := by
  classical
  simp [step, sensitivityAt]

end SpectralPacking

namespace SyndromePacking

abbrev Cube (d : ℕ) := Fin d → Bool
def tr {d : ℕ} (x t : Cube d) : Cube d := fun i => Bool.xor (x i) (t i)

theorem tr_assoc {d : ℕ} (x y v : Cube d) : tr x (tr y v) = tr (tr x y) v := by
  funext i
  change Bool.xor (x i) (Bool.xor (y i) (v i)) = Bool.xor (Bool.xor (x i) (y i)) (v i)
  cases x i <;> cases y i <;> cases v i <;> rfl

theorem tr_cancel {d : ℕ} (x t : Cube d) : tr (tr x t) t = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (t i)) (t i) = x i
  cases x i <;> cases t i <;> rfl

theorem isolate_pattern {V Q : Type} (obs : Q → V → Bool)
    (k : ℕ) (A : Finset V) (hne : A.Nonempty) (hcard : A.card < 2^(k+1)) :
    ∃ x ∈ A, ∃ L : Finset Q, L.card ≤ k ∧
      ∀ y ∈ A, (∀ q ∈ L, obs q x = obs q y) → ∀ q, obs q x = obs q y := by
  classical
  induction k generalizing A with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ∅, by simp, ?_⟩
    intro y hy _ q
    have hc : A.card ≤ 1 := by norm_num at hcard; omega
    rw [Finset.card_le_one.mp hc x hx y hy]
  | succ k ih =>
    by_cases h : ∃ q, ∃ a ∈ A, ∃ b ∈ A, obs q a ≠ obs q b
    · obtain ⟨q, a, ha, b, hb, hab⟩ := h
      let S := A.filter fun x => obs q x = obs q a
      let T := A.filter fun x => obs q x ≠ obs q a
      have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hT : T.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, Ne.symm hab⟩⟩
      have hd : Disjoint S T := by
        apply Finset.disjoint_left.mpr
        intro x hx hy
        exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
      have hu : S ∪ T = A := by
        ext x
        by_cases e : obs q x = obs q a <;> simp [S, T, e]
      have hsum : S.card + T.card = A.card := by
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hhalf : S.card < 2^(k+1) ∨ T.card < 2^(k+1) := by
        rw [pow_succ] at hcard
        omega
      obtain ⟨B, hBA, hBn, hBc, hclosed⟩ :
          ∃ B : Finset V, B ⊆ A ∧ B.Nonempty ∧ B.card < 2^(k+1) ∧
            ∀ x ∈ B, ∀ y ∈ A, obs q x = obs q y → y ∈ B := by
        rcases hhalf with hs | ht
        · refine ⟨S, Finset.filter_subset _ _, hS, hs, ?_⟩
          intro x hx y hy he
          exact Finset.mem_filter.mpr ⟨hy, he.symm.trans (Finset.mem_filter.mp hx).2⟩
        · refine ⟨T, Finset.filter_subset _ _, hT, ht, ?_⟩
          intro x hx y hy he
          exact Finset.mem_filter.mpr ⟨hy, fun e => (Finset.mem_filter.mp hx).2 (he.trans e)⟩
      obtain ⟨x, hx, L, hL, hdet⟩ := ih B hBn hBc
      refine ⟨x, hBA hx, insert q L, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro y hy hag
        exact hdet y (hclosed x hx y hy (hag q (Finset.mem_insert_self _ _)))
          (fun r hr => hag r (Finset.mem_insert_of_mem hr))
    · obtain ⟨x, hx⟩ := hne
      refine ⟨x, hx, ∅, by simp, ?_⟩
      intro y hy _ q
      by_contra he
      exact h ⟨q, x, hx, y, hy, he⟩

theorem active_le_tests {d s : ℕ} {I : Type}
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s)
    (x : Cube d) (L : Finset (Cube d))
    (hdet : ∀ y, (∀ q ∈ L, g (tr q x) = g (tr q y)) → ∀ q, g (tr q x) = g (tr q y)) :
    T.card ≤ L.card*s := by
  classical
  let D := fun q : Cube d => T.filter fun i => g (tr (tr q x) (v i)) ≠ g (tr q x)
  have hcov : T ⊆ L.biUnion D := by
    intro i hi
    by_contra hm
    have hsame : ∀ q ∈ L, g (tr q x) = g (tr q (tr x (v i))) := by
      intro q hq
      by_contra he
      have hdiff : g (tr (tr q x) (v i)) ≠ g (tr q x) := by
        simpa [tr_assoc] using Ne.symm he
      exact hm (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hi, hdiff⟩⟩)
    obtain ⟨z, hz⟩ := hact i hi
    have he := hdet (tr x (v i)) hsame (tr z x)
    exact hz (by simpa [tr_assoc, tr_cancel] using he.symm)
  calc
    T.card ≤ (L.biUnion D).card := Finset.card_le_card hcov
    _ ≤ ∑ q ∈ L, (D q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ L, s := Finset.sum_le_sum fun q _ => hs (tr q x)
    _ = L.card*s := by simp

theorem active_le_cell {d s k : ℕ} {I : Type}
    (T : Finset I) (v : I → Cube d) (g : Cube d → Bool)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s)
    (K A : Finset (Cube d)) (hA : A.Nonempty) (hc : A.card < 2^(k+1))
    (hcell : ∀ x ∈ A, ∀ y, (∀ q ∈ K, g (tr q x) = g (tr q y)) → y ∈ A) :
    T.card ≤ (K.card+k)*s := by
  classical
  obtain ⟨x, hx, L, hL, hdet⟩ :=
    isolate_pattern (fun q x => g (tr q x)) k A hA hc
  apply (active_le_tests T v g hact hs x (K ∪ L) ?_).trans
  · exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (by omega))
  · intro y he
    exact hdet y (hcell x hx y (fun q hq => he q (Finset.mem_union_left _ hq)))
      (fun q hq => he q (Finset.mem_union_right _ hq))

def rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) : Finset (Cube d) :=
  Finset.univ.filter fun z => g z = false ∧ g (tr z t) = true

theorem large_rising {d s k : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s)
    (hn : (2+k)*s < T.card) (t : Cube d) (ht : ∃ z, g (tr z t) ≠ g z) :
    2^(k+1) ≤ (rising g t).card := by
  classical
  let o : Cube d := fun _ => false
  have ho (y : Cube d) : tr o y = y := by
    funext j
    change Bool.xor false (y j) = y j
    cases y j <;> rfl
  have hcomm (y : Cube d) : tr t y = tr y t := by
    funext j
    change Bool.xor (t j) (y j) = Bool.xor (y j) (t j)
    cases t j <;> cases y j <;> rfl
  have hR : (rising g t).Nonempty := by
    obtain ⟨z, hz⟩ := ht
    cases h : g z with
    | false =>
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, ?_⟩⟩
      cases h' : g (tr z t) <;> simp_all
    | true =>
      refine ⟨tr z t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rwa [tr_cancel]⟩⟩
      cases h' : g (tr z t) <;> simp_all
  by_contra! hsmall
  have h := active_le_cell T v g hact hs ({o, t} : Finset _) (rising g t) hR hsmall (by
    intro x hx y hy
    obtain ⟨_, hx₀, hx₁⟩ := Finset.mem_filter.mp hx
    have h₀ := hy o (by simp)
    have h₁ := hy t (by simp)
    rw [ho, ho] at h₀
    rw [hcomm, hcomm] at h₁
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀.symm.trans hx₀, h₁.symm.trans hx₁⟩)
  have hcard : ({o, t} : Finset _).card ≤ 2 := by
    simpa using Finset.card_insert_le o ({t} : Finset _)
  exact hn.not_ge (h.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hcard k)))

theorem sum_indicators {I : Type} (T : Finset I) (p : I → Prop) [DecidablePred p] :
    (∑ i ∈ T, if p i then (1 : ℕ) else 0) = (T.filter p).card := by
  rw [← Finset.sum_filter]
  simp

theorem twice_rising {d : ℕ} (g : Cube d → Bool) (t : Cube d) :
    2 * (rising g t).card = ∑ z, if g (tr z t) ≠ g z then 1 else 0 := by
  classical
  let F : Cube d → ℕ := fun z => if g z = false ∧ g (tr z t) = true then 1 else 0
  let e : Cube d ≃ Cube d :=
    ⟨fun x => tr x t, fun x => tr x t, fun x => tr_cancel x t, fun x => tr_cancel x t⟩
  have he : (∑ z, F (tr z t)) = ∑ z, F z := e.sum_comp F
  have hc : (rising g t).card = ∑ z, F z :=
    (sum_indicators Finset.univ (fun z => g z = false ∧ g (tr z t) = true)).symm
  calc
    _ = (∑ z, F z) + ∑ z, F z := by rw [two_mul, hc]
    _ = (∑ z, F z) + ∑ z, F (tr z t) := congrArg (fun n => (∑ z, F z) + n) he.symm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [F]
      rw [tr_cancel]
      cases g z <;> cases g (tr z t) <;> decide

theorem rank_budget {d s k : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ s)
    (hn : (2+k)*s < T.card) :
    T.card * (2 * 2^(k+1)) ≤ 2^d*s := by
  classical
  calc
    _ = ∑ _i ∈ T, 2 * 2^(k+1) := by simp
    _ ≤ ∑ i ∈ T, 2 * (rising g (v i)).card := by
      exact Finset.sum_le_sum fun i hi =>
        Nat.mul_le_mul_left 2 (large_rising T v g hact hs hn (v i) (hact i hi))
    _ = ∑ z, ∑ i ∈ T, if g (tr z (v i)) ≠ g z then 1 else 0 := by
      simp_rw [twice_rising]
      exact Finset.sum_comm
    _ ≤ ∑ _z : Cube d, s := by
      apply Finset.sum_le_sum
      intro z _
      rw [sum_indicators]
      exact hs z
    _ = _ := by simp [Cube, Fintype.card_pi]

theorem active_le_twenty_eight {d : ℕ} {I : Type} (T : Finset I)
    (v : I → Cube d) (g : Cube d → Bool) (hd : d ≤ 9)
    (hact : ∀ i ∈ T, ∃ z, g (tr z (v i)) ≠ g z)
    (hs : ∀ z, (T.filter fun i => g (tr z (v i)) ≠ g z).card ≤ 4) :
    T.card ≤ 28 := by
  by_contra! hn
  have h := rank_budget (k := 5) T v g hact hs (by omega)
  have hp : (2 : ℕ)^d ≤ 2^9 := Nat.pow_le_pow_right (by decide) hd
  norm_num at h hp
  omega

end SyndromePacking



end Problem
