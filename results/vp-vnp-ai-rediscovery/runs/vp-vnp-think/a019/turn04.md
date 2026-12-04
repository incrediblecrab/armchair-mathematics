```lean
namespace FiberCompression

private def Gate {F V : Type} [CommSemiring F]
    (l : ℕ → MvPolynomial V F) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : F, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyGate {F V : Type} [CommSemiring F]
    {l m : ℕ → MvPolynomial V F} (o s : ℕ)
    (read : ∀ i < s, m (o+i) = l i) (valid : ∀ i < s, Gate l i)
    (k : ℕ) (hk : k < s) : Gate m (o+k) := by
  unfold Gate
  rw [read k hk]
  rcases valid k hk with hv | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr (Or.inl ⟨o+i, by omega, o+j, by omega, by
      rw [read i (by omega), read j (by omega)]
      exact he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨o+i, by omega, o+j, by omega, by
      rw [read i (by omega), read j (by omega)]
      exact he⟩))

private theorem weightedAdd {F V : Type} [CommSemiring F]
    {p q : MvPolynomial V F} {s t b : ℕ}
    (hp : Computes p s) (hq : Computes q t) (c : F) (hb : s+t+3 ≤ b) :
    Computes (C c * p + q) b := by
  obtain ⟨l, hl, u, hu, hou⟩ := hp
  obtain ⟨g, hg, v, hv, hov⟩ := hq
  let m (i : ℕ) := if i < s then l i else if i < s+t then g (i-s)
    else if i = s+t then C c else if i = s+t+1 then C c * p else C c * p + q
  have left (i : ℕ) (hi : i < s) : m i = l i := by simp [m, hi]
  have right (i : ℕ) (hi : i < t) : m (s+i) = g i := by
    simp [m, show ¬ s+i < s by omega, show s+i < s+t by omega]
  have scalar : m (s+t) = C c := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  have prodSlot : m (s+t+1) = C c * p := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  have last (i : ℕ) (hi : s+t+2 ≤ i) : m i = C c * p + q := by
    dsimp only [m]
    split_ifs <;> first | rfl | omega
  refine ⟨m, ?_, s+t+2, by omega, last _ le_rfl⟩
  intro i _
  change Gate m i
  by_cases hil : i < s
  · have hr (j : ℕ) (hj : j < s) : m (0+j) = l j := by simpa using left j hj
    simpa only [Nat.zero_add] using copyGate 0 s hr hl i hil
  by_cases hir : i < s+t
  · have h := copyGate s t right hg (i-s) (by omega)
    rwa [show s+(i-s) = i by omega] at h
  by_cases he : i = s+t
  · subst i
    exact Or.inr (Or.inl ⟨c, scalar⟩)
  by_cases he' : i = s+t+1
  · subst i
    exact Or.inr (Or.inr (Or.inr ⟨s+t, by omega, u, by omega, by
      rw [prodSlot, scalar, left u hu, hou]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨s+t+1, by omega, s+v, by omega, by
      rw [last i (by omega), prodSlot, right v hv, hov]⟩))

private theorem zeroTape {F V : Type} [CommSemiring F] {b : ℕ} (hb : 0 < b) :
    Computes (0 : MvPolynomial V F) b :=
  ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, hb, rfl⟩

theorem computes_weighted_sum {F V : Type} [CommSemiring F] {s : ℕ}
    (k : ℕ) (p : Fin k → MvPolynomial V F) (c : Fin k → F)
    (hp : ∀ j, Computes (p j) s) (b : ℕ) (hb : 1+k*(s+3) ≤ b) :
    Computes (∑ j, C (c j) * p j) b := by
  induction k generalizing b with
  | zero =>
    have h : 1 ≤ b := by simpa using hb
    simpa using (zeroTape (F := F) (V := V) (b := b) (by omega))
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have ht := ih (fun j => p j.succ) (fun j => c j.succ)
      (fun j => hp j.succ) (1+k*(s+3)) le_rfl
    apply weightedAdd (hp 0) ht (c 0)
    calc
      s+(1+k*(s+3))+3 = 1+(k+1)*(s+3) := by ring
      _ ≤ b := hb

private theorem sumTape {F V I : Type} [CommSemiring F] {s : ℕ}
    (T : Finset I) (p : I → MvPolynomial V F) (h : ∀ i, Computes (p i) s) :
    Computes (∑ i ∈ T, p i) (1+T.card*(s+3)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (zeroTape (F := F) (V := V) (b := 1) (by decide))
  | @insert i T hi ih =>
    have hb : s+(1+T.card*(s+3))+3 ≤ 1+(insert i T).card*(s+3) := by
      simp [hi, Nat.add_mul] <;> omega
    simpa [hi] using weightedAdd (h i) ih (1 : F) hb

private noncomputable def spec {F V : Type} [Field F] {r : ℕ} (z : Fin r → F) :
    MvPolynomial (V ⊕ Fin r) F →ₐ[F] MvPolynomial V F :=
  aeval (Sum.elim X fun i => C (z i))

private theorem specTape {F V : Type} [Field F] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s) (z : Fin r → F) :
    Computes (spec z p) s := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun j => spec z (l j), ?_, k, hk, congrArg (spec z) hout⟩
  intro j hj
  rcases hl j hj with ⟨x, hx⟩ | ⟨c, hc⟩ | ⟨u, hu, v, hv, ha⟩ | ⟨u, hu, v, hv, hm⟩
  · cases x with
    | inl x => exact Or.inl ⟨x, by simp [spec, hx]⟩
    | inr i => exact Or.inr (Or.inl ⟨z i, by simp [spec, hx]⟩)
  · exact Or.inr (Or.inl ⟨c, by simp [spec, hc]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, by simp [ha]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, by simp [hm]⟩))

private def bits {F : Type} [Field F] {r : ℕ} (e : Fin r → Bool) (i : Fin r) : F :=
  if e i then 1 else 0

private theorem specBits {F V : Type} [Field F] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (e : Fin r → Bool) :
    aeval (Sum.elim (X : V → MvPolynomial V F) (fun i => if e i then 1 else 0)) p =
      spec (bits e) p := by
  have hh : (fun i : Fin r => if e i then (1 : MvPolynomial V F) else 0) =
      fun i => C (bits (F := F) e i) := by
    funext i
    cases h : e i <;> simp [bits, h]
  rw [hh]
  rfl

private theorem momentWeights {F : Type} [Field F] (n : ℕ) (x : Fin n → F)
    (hx : Function.Injective x) (b : ℕ → F) :
    ∃ w : Fin n → F, ∀ k < n, ∑ i, w i * x i ^ k = b k := by
  classical
  induction n generalizing b with
  | zero => exact ⟨Fin.elim0, by omega⟩
  | succ n ih =>
    let v (i : Fin n) := x i.succ
    have hv : Function.Injective v := by
      intro i j h
      have h' : i.succ = j.succ := hx h
      simpa using h'
    let diff (k : ℕ) := b (k+1) - x 0 * b k
    obtain ⟨d, hd⟩ := ih v hv diff
    let c (i : Fin n) := d i / (v i - x 0)
    have hc (i : Fin n) : c i * (v i - x 0) = d i := by
      apply div_mul_cancel₀
      exact sub_ne_zero.mpr fun he => Fin.succ_ne_zero i (hx he)
    let w : Fin (n+1) → F := Fin.cons (b 0 - ∑ i, c i) c
    have step (k : ℕ) (hk : k < n) :
        (∑ j, w j * x j ^ (k+1)) - x 0 * (∑ j, w j * x j ^ k) = diff k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ]
      have h0 : w 0 * x 0 ^ (k+1) - x 0 * (w 0 * x 0 ^ k) = 0 := by rw [pow_succ]; ring
      rw [h0, zero_add, ← hd k hk]
      apply Finset.sum_congr rfl
      intro i _
      change c i * v i ^ (k+1) - x 0 * (c i * v i ^ k) = d i * v i ^ k
      rw [← hc i, pow_succ]
      ring
    refine ⟨w, ?_⟩
    intro k
    induction k with
    | zero => intro _; simp [Fin.sum_univ_succ, w]
    | succ k ihk =>
      intro hk
      have hs := step k (by omega)
      rw [ihk (by omega)] at hs
      simpa only [diff, sub_add_cancel] using congrArg (fun y : F => y + x 0 * b k) hs

def holes {r : ℕ} (d : Fin r → ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i => d i = 0

def missing {V : Type} {r : ℕ} (d : (V ⊕ Fin r) →₀ ℕ) : Finset (Fin r) :=
  holes fun i => d (.inr i)

def massDegree {V : Type} {r : ℕ} (mass : Fin r → ℕ) (d : (V ⊕ Fin r) →₀ ℕ) : ℕ :=
  ∑ i, mass i * d (.inr i)

private def masked {F : Type} [Field F] {r : ℕ}
    (S : Finset (Fin r)) (mass : Fin r → ℕ) (z : F) (i : Fin r) : F :=
  if i ∈ S then 0 else z ^ mass i

private theorem maskedPower {F : Type} [Field F] {r : ℕ}
    (S : Finset (Fin r)) (mass : Fin r → ℕ) (z : F) (d : Fin r → ℕ) :
    (∏ i, masked S mass z i ^ d i) =
      if S ⊆ holes d then z ^ (∑ i, mass i * d i) else 0 := by
  classical
  by_cases h : S ⊆ holes d
  · have flat (T : Finset (Fin r)) :
        (∏ i ∈ T, z ^ (mass i * d i)) = z ^ (∑ i ∈ T, mass i * d i) := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert i T hi ih => simp [hi, ih, pow_add]
    rw [if_pos h, ← flat Finset.univ]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · have hz : d i = 0 := (Finset.mem_filter.mp (h hi)).2
      simp [hz]
    · simp [masked, hi, pow_mul]
  · rw [if_neg h]
    obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    have hne : d i ≠ 0 := by simpa [holes] using hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [masked, hi, hne]

private theorem boolPower {F : Type} [Field F] {r : ℕ} (d : Fin r → ℕ) :
    (∑ e : Fin r → Bool, ∏ i, (bits (F := F) e i) ^ d i) = (2:F) ^ (holes d).card := by
  classical
  let a (i : Fin r) (b : Bool) : F := (if b then 1 else 0) ^ d i
  have hu : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  have ha (i : Fin r) : ∑ b : Bool, a i b = if d i = 0 then (2:F) else 1 := by
    by_cases hi : d i = 0 <;> simp [hu, a, hi, one_add_one_eq_two]
  change (∑ e : Fin r → Bool, ∏ i, a i (e i)) = _
  rw [← Fintype.prod_sum]
  simp_rw [ha]
  calc
    _ = ∏ _i ∈ holes d, (2:F) := by rw [holes, Finset.prod_filter]
    _ = _ := by simp

private theorem specMonomial {F V : Type} [Field F] [Fintype V] {r : ℕ}
    (z : Fin r → F) (d : (V ⊕ Fin r) →₀ ℕ) (c : F) :
    spec z (monomial d c) =
      (C c * ∏ j : V, X j ^ d (.inl j)) * C (∏ i, z i ^ d (.inr i)) := by
  classical
  let v : V ⊕ Fin r → MvPolynomial V F := Sum.elim X (fun i => C (z i))
  change aeval v (monomial d c) = _
  rw [aeval_monomial]
  have hprod : d.prod (fun j k => v j ^ k) = ∏ j, v j ^ d j := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro j _ hj
    have hz : d j = 0 := by simpa [Finsupp.mem_support_iff] using hj
    simp [hz]
  change C c * d.prod (fun j k => v j ^ k) = _
  rw [hprod, Fintype.prod_sum_type]
  simp [v, mul_assoc]

theorem coded_mask_computes {F V : Type} [Field F] [Fintype V] {r D s : ℕ}
    (mass : Fin r → ℕ) (x : Fin (D+1) → F) (hx : Function.Injective x)
    (T : Finset (Finset (Fin r))) (c : Finset (Fin r) → ℕ → F)
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s)
    (hD : ∀ d ∈ p.support, massDegree mass d ≤ D)
    (hcert : ∀ d ∈ p.support, (2:F) ^ (missing d).card =
      ∑ S ∈ T, if S ⊆ missing d then c S (massDegree mass d) else 0) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p) (1+T.card*(1+(D+1)*(s+3)+3)) := by
  classical
  choose w hw using fun S => momentWeights (D+1) x hx (c S)
  let m (d : (V ⊕ Fin r) →₀ ℕ) := monomial d (p.coeff d)
  have expand (z : Fin r → F) : spec z p = ∑ d ∈ p.support, spec z (m d) := by
    rw [← map_sum]
    exact congrArg (spec z) p.as_sum
  have oneMon (d : (V ⊕ Fin r) →₀ ℕ) (hd : d ∈ p.support) :
      (∑ e : Fin r → Bool, spec (bits e) (m d)) =
        ∑ S ∈ T, ∑ j, C (w S j) * spec (masked S mass (x j)) (m d) := by
    let b : MvPolynomial V F := C (p.coeff d) * ∏ i : V, X i ^ d (.inl i)
    let a (i : Fin r) := d (.inr i)
    have ev (z : Fin r → F) : spec z (m d) = b * C (∏ i, z i ^ a i) :=
      specMonomial z d (p.coeff d)
    have row (S : Finset (Fin r)) :
        (∑ j, w S j * ∏ i, masked S mass (x j) i ^ a i) =
          if S ⊆ holes a then c S (massDegree mass d) else 0 := by
      by_cases hs : S ⊆ holes a
      · simp only [maskedPower, if_pos hs]
        exact hw S _ (Nat.lt_succ_of_le (hD d hd))
      · simp [maskedPower, hs]
    have hm : (∑ e : Fin r → Bool, ∏ i, (bits (F := F) e i) ^ a i) =
        ∑ S ∈ T, ∑ j, w S j * ∏ i, masked S mass (x j) i ^ a i := by
      calc
        _ = (2:F) ^ (missing d).card := boolPower a
        _ = _ := (hcert d hd).trans (Finset.sum_congr rfl fun S _ => (row S).symm)
    have H := congrArg (fun y : F => b * C y) hm
    simp only [map_sum, Finset.mul_sum, map_mul] at H
    simp_rw [ev]
    exact H.trans (Finset.sum_congr rfl fun S _ =>
      Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)
  have total : (∑ e : Fin r → Bool, spec (bits e) p) =
      ∑ S ∈ T, ∑ j, C (w S j) * spec (masked S mass (x j)) p := by
    calc
      _ = ∑ d ∈ p.support, ∑ e : Fin r → Bool, spec (bits e) (m d) := by
        simp_rw [expand]
        rw [Finset.sum_comm]
      _ = ∑ d ∈ p.support, ∑ S ∈ T, ∑ j,
          C (w S j) * spec (masked S mass (x j)) (m d) := Finset.sum_congr rfl oneMon
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro S _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [expand, Finset.mul_sum]
  simp_rw [specBits]
  rw [total]
  apply sumTape
  intro S
  exact computes_weighted_sum (D+1) (fun j => spec (masked S mass (x j)) p) (w S)
    (fun j => specTape p hp _) _ le_rfl

-- Invert the subset-incidence matrix only on the traces actually needed.
-- T need not contain the subsets of its members.
private noncomputable def zetaTable {F : Type} [Field F] {r : ℕ}
    (T : Finset (Finset (Fin r))) (f : Finset (Fin r) → F) :
    ℕ → Finset (Fin r) → F
  | 0, _ => 0
  | k+1, H =>
    if H.card = k then
      f H - ∑ S ∈ T.filter (fun S => S ⊆ H ∧ S ≠ H), zetaTable T f k S
    else zetaTable T f k H

private theorem zetaWeights {F : Type} [Field F] {r : ℕ}
    (T : Finset (Finset (Fin r))) (f : Finset (Fin r) → F) :
    ∃ c : Finset (Fin r) → F, ∀ H ∈ T,
      (∑ S ∈ T, if S ⊆ H then c S else 0) = f H := by
  classical
  have steady (S : Finset (Fin r)) (l : ℕ) (hl : S.card < l) :
      ∀ m, l ≤ m → zetaTable T f m S = zetaTable T f l S := by
    intro m
    induction m with
    | zero =>
      intro h
      have he : l = 0 := by omega
      rw [he]
    | succ m ih =>
      intro h
      by_cases he : l = m+1
      · rw [he]
      · have hm : l ≤ m := by omega
        rw [zetaTable, if_neg (show S.card ≠ m by omega)]
        exact ih hm
  let c (S : Finset (Fin r)) := zetaTable T f (S.card+1) S
  have formula (H : Finset (Fin r)) :
      c H = f H - ∑ S ∈ T.filter (fun S => S ⊆ H ∧ S ≠ H), c S := by
    change zetaTable T f (H.card+1) H = _
    rw [zetaTable, if_pos rfl]
    apply congrArg (fun y : F => f H - y)
    apply Finset.sum_congr rfl
    intro S hS
    obtain ⟨hsub, hne⟩ := (Finset.mem_filter.mp hS).2
    have hlt : S.card < H.card := Finset.card_lt_card (lt_of_le_of_ne hsub hne)
    exact steady S (S.card+1) (by omega) H.card (by omega)
  refine ⟨c, ?_⟩
  intro H hH
  have he : T.filter (fun S => S ⊆ H) =
      insert H (T.filter (fun S => S ⊆ H ∧ S ≠ H)) := by
    ext S
    by_cases hs : S = H
    · subst S
      simp [hH]
    · simp [hs]
  have hn : H ∉ T.filter (fun S => S ⊆ H ∧ S ≠ H) := by simp
  rw [← Finset.sum_filter, he, Finset.sum_insert hn, formula H, sub_add_cancel]

-- Only the intersection of the missing set with A is observed. At a fixed
-- weighted degree, that trace need determine the Boolean moment, not the
-- monomial or even its full witness support. Inactive degrees cost no traces.
theorem projected_mask_computes {F V : Type} [Field F] [Fintype V] {r D s : ℕ}
    (mass : Fin r → ℕ) (x : Fin (D+1) → F) (hx : Function.Injective x)
    (A : Finset (Fin r)) (T : Finset (Finset (Fin r))) (hA : ∀ S ∈ T, S ⊆ A)
    (active : ℕ → Prop) (b : ℕ → Finset (Fin r) → F)
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s)
    (hD : ∀ d ∈ p.support, massDegree mass d ≤ D)
    (htrace : ∀ d ∈ p.support, active (massDegree mass d) →
      missing d ∩ A ∈ T ∧ b (massDegree mass d) (missing d ∩ A) = (2:F) ^ (missing d).card)
    (hskip : ∀ d ∈ p.support, ¬active (massDegree mass d) → (2:F) ^ (missing d).card = 0) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p) (1+T.card*(1+(D+1)*(s+3)+3)) := by
  classical
  choose c hc using fun k => zetaWeights T (b k)
  apply coded_mask_computes mass x hx T (fun S k => if active k then c k S else 0) p hp hD
  intro d hd
  let k := massDegree mass d
  let H := missing d
  change (2:F)^H.card = ∑ S ∈ T, if S ⊆ H then (if active k then c k S else 0) else 0
  by_cases hk : active k
  · obtain ⟨hmem, hval⟩ := htrace d hd hk
    calc
      _ = b k (H ∩ A) := hval.symm
      _ = ∑ S ∈ T, if S ⊆ H ∩ A then c k S else 0 := (hc k _ hmem).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro S hS
        have he : S ⊆ H ∩ A ↔ S ⊆ H :=
          ⟨fun h i hi => (Finset.mem_inter.mp (h hi)).1,
           fun h i hi => Finset.mem_inter.mpr ⟨h hi, hA S hS hi⟩⟩
        simp [he, hk]
  · have hz : (2:F)^H.card = 0 := hskip d hd hk
    simp [hz, hk]

def masks (r t : ℕ) : Finset (Finset (Fin r)) :=
  Finset.univ.filter fun S => S.card ≤ t

theorem masked_diagonal_computes {F V : Type} [Field F] [Fintype V]
    (h2 : (2 : F) = 0) {r t D s : ℕ} (x : Fin (D+1) → F) (hx : Function.Injective x)
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s)
    (hD : ∀ d ∈ p.support, (∑ i : Fin r, d (.inr i)) ≤ D)
    (ht : ∀ d ∈ p.support, r ≤ (∑ i : Fin r, d (.inr i)) →
      (holes fun i : Fin r => d (.inr i)).card ≤ t) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p)
      (1+(masks r t).card*(1+(D+1)*(s+3)+3)) := by
  classical
  apply projected_mask_computes (fun _ => 1) x hx Finset.univ (masks r t)
    (fun _ _ => Finset.subset_univ _) (fun k => r ≤ k) (fun _ H => (2:F)^H.card) p hp
  · simpa [massDegree] using hD
  · intro d hd hk
    have h := ht d hd (by simpa [massDegree] using hk)
    simpa [masks, missing] using h
  · intro d _ hk
    have high : ¬r ≤ ∑ i : Fin r, d (.inr i) := by simpa [massDegree] using hk
    have hn : missing d ≠ ∅ := by
      intro hz
      have hpos (i : Fin r) : 1 ≤ d (.inr i) := by
        by_contra! hi
        have hm : i ∈ missing d := by
          simp [missing, holes, show d (.inr i) = 0 by omega]
        simp [hz] at hm
      have hle := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpos i
      exact high (by simpa using hle)
    have hc : (missing d).card ≠ 0 := by simpa using hn
    simp [h2, hc]

-- Zero coordinate weights require only one field element. Thus this bound
-- also works over F₂, for unbounded witness degree and unbounded hole counts.
theorem witness_profile_count_computes {F V : Type} [Field F] [Fintype V] {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) F) (hp : Computes p s) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V F)
      (fun i => if e i then 1 else 0)) p)
      (1+(p.support.image (fun d => missing d)).card*(s+7)) := by
  classical
  let T := p.support.image (fun d => missing d)
  let x : Fin (0+1) → F := fun _ => 1
  have hx : Function.Injective x := fun _ _ _ => Subsingleton.elim _ _
  have h := projected_mask_computes (D := 0) (fun _ : Fin r => 0) x hx Finset.univ T
    (fun _ _ => Finset.subset_univ _) (fun _ => True) (fun _ H => (2:F)^H.card) p hp
    (by simp [massDegree])
    (by
      intro d hd _
      have hm : missing d ∈ T := Finset.mem_image_of_mem _ hd
      simpa using hm)
    (by intro d hd hn; exact (hn trivial).elim)
  have cost : 1+(0+1)*(s+3)+3 = s+7 := by ring
  simpa only [cost, T] using h

end FiberCompression
```
