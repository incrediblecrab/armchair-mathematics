/-
Pending (December 19, 2026): single green test for S(3;2,2,k) (arXiv:2612.27463v1): not sufficient for every k ≥ 13 with k mod 11 ∉ {6,...,9} (uniform construction for k ≥ 21). Compiled on lean-sandbox.yml (schur_uniform run 50537156635, schur_from13 run 50537569010, standard axioms; planted defects fail). NOT YET a result: review under way. Construction, proof and Lean by Claude Opus 5.5.
-/
import Mathlib

/-!
# The single green test never gives the threshold of S(3;2,2,k) for k ≥ 21

Source: T. Ahmed, L. Boza, M. P. Revuelta, "Exact values and extremal colorings for the three-color
off-diagonal generalized Schur numbers S(3; 2, 2, k)", arXiv:2612.27463v1 (December 16, 2026). Their final
question: "For k ≥ 6 with k mod 11 ∉ {6,7,8,9}, determine when the single equation x+y+(k-2)z=t in green
gives the correct threshold." A test family is *sufficient* if every coloring of [S(3;2,2,k)] with red and blue
sum-free has a green solution of one of its tests (variables need not be distinct). By their Theorem 1.1,
S(3;2,2,k) = 9k-4, or 9k-5 if k ≡ 1 (mod 5); that value is cited here, not formalized.

Construction (Claude Opus 5.5, December 19, 2026): let L ≥ 6, m ∈ {6L+4, 6L+5} with 5 ∤ m, and w with
5w ≡ 1 (mod m). Color n by the residue r(n) = w n mod m: green if r ∈ [0, L] ∪ [m-L, m-1], blue if
r ∈ [L+1, 2L+1] ∪ [m-2L-1, m-L-1], red otherwise. For 3L+3 ≤ k ≤ 3L+5 this coloring of [N], N ≤ 10k-11, has red
and blue sum-free and no green solution of x + y + (k-2) z = t. Every k ≥ 21 is covered by L = (k-3)/3.
-/

/-- The paper's notion: the single green test `x + y + (k-2) z = t` is sufficient on `[N] = {1,…,N}`. -/
def SingleTestSufficient (k N : ℕ) : Prop :=
  ∀ R B G : Finset ℕ, R ∪ B ∪ G = Finset.Icc 1 N → Disjoint R B → Disjoint R G → Disjoint B G →
    (∀ x ∈ R, ∀ y ∈ R, x + y ∉ R) → (∀ x ∈ B, ∀ y ∈ B, x + y ∉ B) →
    ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, x + y + (k - 2) * z ∈ G

/-- The value of S(3;2,2,k) from arXiv:2612.27463, Theorem 1.1 (cited, not proved here). -/
def Sval (k : ℕ) : ℕ := if k % 5 = 1 then 9 * k - 5 else 9 * k - 4

namespace SchurUniform

lemma mod_cases3 {a m : ℕ} (h : a < 3 * m) :
    (a < m ∧ a % m = a) ∨ (m ≤ a ∧ a < 2 * m ∧ a % m = a - m) ∨ (2 * m ≤ a ∧ a % m = a - 2 * m) := by
  rcases lt_or_ge a m with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  rcases lt_or_ge a (2 * m) with h2 | h2
  · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
  · refine Or.inr (Or.inr ⟨h2, ?_⟩)
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

lemma res_add (m w a b : ℕ) : (w * (a + b)) % m = ((w * a) % m + (w * b) % m) % m := by
  rw [mul_add, Nat.add_mod]

lemma res_lin (m w x y c z : ℕ) :
    (w * (x + y + c * z)) % m = ((w * x) % m + (w * y) % m + c * ((w * z) % m)) % m := by
  have h1 : (w * x) % m ≡ w * x [MOD m] := Nat.mod_modEq _ _
  have h2 : (w * y) % m ≡ w * y [MOD m] := Nat.mod_modEq _ _
  have h3 : c * ((w * z) % m) ≡ c * (w * z) [MOD m] := (Nat.mod_modEq _ _).mul_left c
  have h4 := (h1.add h2).add h3
  have e : w * (x + y + c * z) = w * x + w * y + c * (w * z) := by ring
  rw [e]
  exact h4.symm

/-- `5 r ≡ n (mod m)` for `r = w n mod m`, when `5 w ≡ 1`. -/
lemma five_res (m w n : ℕ) (hm : 1 < m) (hw : (5 * w) % m = 1) :
    (5 * ((w * n) % m)) % m = n % m := by
  have h1 : 5 * ((w * n) % m) ≡ 5 * (w * n) [MOD m] := (Nat.mod_modEq _ _).mul_left 5
  have h2 : 5 * w ≡ 1 [MOD m] := by
    unfold Nat.ModEq; rw [hw, Nat.mod_eq_of_lt hm]
  have h3 : 5 * w * n ≡ 1 * n [MOD m] := h2.mul_right n
  have e : 5 * (w * n) = 5 * w * n := by ring
  rw [e] at h1
  have := h1.trans h3
  rw [one_mul] at this
  exact this

/-- The only green integer in `[1, 9]` is `5`, and its residue is `1`. -/
lemma small_green (L m w n : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5)
    (hw : (5 * w) % m = 1) (hn1 : 1 ≤ n) (hn9 : n ≤ 9)
    (hg : (w * n) % m ≤ L ∨ m - L ≤ (w * n) % m) : n = 5 ∧ (w * n) % m = 1 := by
  have hm1 : 1 < m := by omega
  have h5 := five_res m w n hm1 hw
  rw [Nat.mod_eq_of_lt (show n < m by omega)] at h5
  have hlt : (w * n) % m < m := Nat.mod_lt _ (by omega)
  generalize (w * n) % m = r at hg h5 hlt ⊢
  have hdm := Nat.div_add_mod (5 * r) m
  rw [h5] at hdm
  generalize (5 * r) / m = q at hdm
  have hq : q < 5 := by
    by_contra hq
    push Not at hq
    have : m * 5 ≤ m * q := Nat.mul_le_mul_left m hq
    omega
  interval_cases q <;> omega

/-- The three color classes of the construction, as subsets of `[N]`. -/
def Rset (L m w N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => 2 * L + 2 ≤ (w * n) % m ∧ (w * n) % m ≤ m - 2 * L - 2)
def Bset (L m w N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (L + 1 ≤ (w * n) % m ∧ (w * n) % m ≤ 2 * L + 1) ∨
    (m - 2 * L - 1 ≤ (w * n) % m ∧ (w * n) % m ≤ m - L - 1))
def Gset (L m w N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => (w * n) % m ≤ L ∨ m - L ≤ (w * n) % m)

lemma mem_R {L m w N n : ℕ} : n ∈ Rset L m w N ↔
    (1 ≤ n ∧ n ≤ N) ∧ (2 * L + 2 ≤ (w * n) % m ∧ (w * n) % m ≤ m - 2 * L - 2) := by
  simp [Rset]
lemma mem_B {L m w N n : ℕ} : n ∈ Bset L m w N ↔
    (1 ≤ n ∧ n ≤ N) ∧ ((L + 1 ≤ (w * n) % m ∧ (w * n) % m ≤ 2 * L + 1) ∨
      (m - 2 * L - 1 ≤ (w * n) % m ∧ (w * n) % m ≤ m - L - 1)) := by
  simp [Bset]
lemma mem_G {L m w N n : ℕ} : n ∈ Gset L m w N ↔
    (1 ≤ n ∧ n ≤ N) ∧ ((w * n) % m ≤ L ∨ m - L ≤ (w * n) % m) := by
  simp [Gset]

lemma part (L m w N : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5) :
    Rset L m w N ∪ Bset L m w N ∪ Gset L m w N = Finset.Icc 1 N := by
  ext n
  rw [Finset.mem_union, Finset.mem_union, mem_R, mem_B, mem_G, Finset.mem_Icc]
  have hlt : (w * n) % m < m := Nat.mod_lt _ (by omega)
  generalize (w * n) % m = r at hlt ⊢
  omega

lemma disjRB (L m w N : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5) :
    Disjoint (Rset L m w N) (Bset L m w N) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [mem_R] at h1
  rw [mem_B] at h2
  generalize (w * n) % m = r at h1 h2
  omega

lemma disjRG (L m w N : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5) :
    Disjoint (Rset L m w N) (Gset L m w N) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [mem_R] at h1
  rw [mem_G] at h2
  generalize (w * n) % m = r at h1 h2
  omega

lemma disjBG (L m w N : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5) :
    Disjoint (Bset L m w N) (Gset L m w N) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  rw [mem_B] at h1
  rw [mem_G] at h2
  generalize (w * n) % m = r at h1 h2
  omega

lemma red_sf (L m w N : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5) :
    ∀ x ∈ Rset L m w N, ∀ y ∈ Rset L m w N, x + y ∉ Rset L m w N := by
  intro x hx y hy hxy
  rw [mem_R] at hx hy hxy
  have key := res_add m w x y
  have ha : (w * x) % m < m := Nat.mod_lt _ (by omega)
  have hb : (w * y) % m < m := Nat.mod_lt _ (by omega)
  have hx2 := hx.2
  have hy2 := hy.2
  have hxy2 := hxy.2
  clear hx hy hxy
  generalize (w * x) % m = a at hx2 ha key
  generalize (w * y) % m = b at hy2 hb key
  generalize (w * (x + y)) % m = c at hxy2 key
  rcases mod_cases3 (show a + b < 3 * m by omega) with h | h | h <;> omega

lemma blue_sf (L m w N : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5) :
    ∀ x ∈ Bset L m w N, ∀ y ∈ Bset L m w N, x + y ∉ Bset L m w N := by
  intro x hx y hy hxy
  rw [mem_B] at hx hy hxy
  have key := res_add m w x y
  have ha : (w * x) % m < m := Nat.mod_lt _ (by omega)
  have hb : (w * y) % m < m := Nat.mod_lt _ (by omega)
  have hx2 := hx.2
  have hy2 := hy.2
  have hxy2 := hxy.2
  clear hx hy hxy
  generalize (w * x) % m = a at hx2 ha key
  generalize (w * y) % m = b at hy2 hb key
  generalize (w * (x + y)) % m = c at hxy2 key
  rcases mod_cases3 (show a + b < 3 * m by omega) with h | h | h <;> omega

/-- Residue arithmetic for the green test: with `r(z) = 1` and `k - 2 ∈ [3L+1, 3L+3]`, the residue of
`x + y + (k-2) z` is never green when those of `x` and `y` are. -/
lemma green_res (L m k a b c : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5)
    (hk1 : 3 * L + 3 ≤ k) (hk2 : k ≤ 3 * L + 5) (ha : a < m) (hb : b < m)
    (hga : a ≤ L ∨ m - L ≤ a) (hgb : b ≤ L ∨ m - L ≤ b) (hc : c = (a + b + (k - 2)) % m) :
    ¬ (c ≤ L ∨ m - L ≤ c) := by
  rcases mod_cases3 (show a + b + (k - 2) < 3 * m by omega) with h | h | h <;> omega

lemma green_free (k N L m w : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5)
    (hw : (5 * w) % m = 1) (hk1 : 3 * L + 3 ≤ k) (hk2 : k ≤ 3 * L + 5) (hN : N ≤ 10 * k - 11) :
    ∀ x ∈ Gset L m w N, ∀ y ∈ Gset L m w N, ∀ z ∈ Gset L m w N,
      x + y + (k - 2) * z ∉ Gset L m w N := by
  intro x hx y hy z hz ht
  rw [mem_G] at hx hy hz ht
  have ge5 : ∀ n, 1 ≤ n → ((w * n) % m ≤ L ∨ m - L ≤ (w * n) % m) → 5 ≤ n := by
    intro n hn hg
    by_contra h
    have := (small_green L m w n hL hm hw hn (by omega) hg).1
    omega
  have hx5 := ge5 x hx.1.1 hx.2
  have hy5 := ge5 y hy.1.1 hy.2
  have htN := ht.1.2
  have hz9 : z ≤ 9 := by
    by_contra h
    have h10 : 10 ≤ z := by omega
    have : (k - 2) * 10 ≤ (k - 2) * z := Nat.mul_le_mul_left _ h10
    omega
  have hz1 := (small_green L m w z hL hm hw hz.1.1 hz9 hz.2).2
  have key := res_lin m w x y (k - 2) z
  rw [hz1, mul_one] at key
  exact green_res L m k _ _ _ hL hm hk1 hk2 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    hx.2 hy.2 key ht.2

theorem core (k N L m w : ℕ) (hL : 6 ≤ L) (hm : m = 6 * L + 4 ∨ m = 6 * L + 5)
    (hw : (5 * w) % m = 1) (hk1 : 3 * L + 3 ≤ k) (hk2 : k ≤ 3 * L + 5) (hN : N ≤ 10 * k - 11) :
    ¬ SingleTestSufficient k N := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, ht⟩ := hS (Rset L m w N) (Bset L m w N) (Gset L m w N)
    (part L m w N hL hm) (disjRB L m w N hL hm) (disjRG L m w N hL hm) (disjBG L m w N hL hm)
    (red_sf L m w N hL hm) (blue_sf L m w N hL hm)
  exact green_free k N L m w hL hm hw hk1 hk2 hN x hx y hy z hz ht

/-- For every `k ≥ 21` and every `N ≤ 10k - 11` the single green test is not sufficient on `[N]`. -/
theorem single_test_not_sufficient_ge21 (k N : ℕ) (hk : 21 ≤ k) (hN : N ≤ 10 * k - 11) :
    ¬ SingleTestSufficient k N := by
  set L := (k - 3) / 3 with hL
  have hL6 : 6 ≤ L := by omega
  have hk1 : 3 * L + 3 ≤ k := by omega
  have hk2 : k ≤ 3 * L + 5 := by omega
  by_cases h1 : L % 5 = 1
  · -- m = 6L+5 ≡ 1 (mod 5), w = (4m+1)/5
    have hw : (5 * ((4 * (6 * L + 5) + 1) / 5)) % (6 * L + 5) = 1 := by
      have e : 5 * ((4 * (6 * L + 5) + 1) / 5) = 4 * (6 * L + 5) + 1 := by omega
      rw [e, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
    exact core k N L (6 * L + 5) _ hL6 (Or.inr rfl) hw hk1 hk2 hN
  · -- m = 6L+4, which is ≡ 4, 1, 2, 3 (mod 5) for L ≡ 0, 2, 3, 4
    have hm5 : (6 * L + 4) % 5 = 4 ∨ (6 * L + 4) % 5 = 1 ∨ (6 * L + 4) % 5 = 2 ∨ (6 * L + 4) % 5 = 3 := by
      omega
    rcases hm5 with h | h | h | h
    · have hw : (5 * ((6 * L + 4 + 1) / 5)) % (6 * L + 4) = 1 := by
        have e : 5 * ((6 * L + 4 + 1) / 5) = 1 * (6 * L + 4) + 1 := by omega
        rw [e, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      exact core k N L (6 * L + 4) _ hL6 (Or.inl rfl) hw hk1 hk2 hN
    · have hw : (5 * ((4 * (6 * L + 4) + 1) / 5)) % (6 * L + 4) = 1 := by
        have e : 5 * ((4 * (6 * L + 4) + 1) / 5) = 4 * (6 * L + 4) + 1 := by omega
        rw [e, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      exact core k N L (6 * L + 4) _ hL6 (Or.inl rfl) hw hk1 hk2 hN
    · have hw : (5 * ((2 * (6 * L + 4) + 1) / 5)) % (6 * L + 4) = 1 := by
        have e : 5 * ((2 * (6 * L + 4) + 1) / 5) = 2 * (6 * L + 4) + 1 := by omega
        rw [e, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      exact core k N L (6 * L + 4) _ hL6 (Or.inl rfl) hw hk1 hk2 hN
    · have hw : (5 * ((3 * (6 * L + 4) + 1) / 5)) % (6 * L + 4) = 1 := by
        have e : 5 * ((3 * (6 * L + 4) + 1) / 5) = 3 * (6 * L + 4) + 1 := by omega
        rw [e, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]
      exact core k N L (6 * L + 4) _ hL6 (Or.inl rfl) hw hk1 hk2 hN

/-- Main result: for every `k ≥ 21` the single green test does not give the threshold `S(3;2,2,k)`
(value cited from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_fails_at_threshold (k : ℕ) (hk : 21 ≤ k) : ¬ SingleTestSufficient k (Sval k) := by
  apply single_test_not_sufficient_ge21 k _ hk
  unfold Sval
  split_ifs <;> omega

end SchurUniform

/-! ## k = 13, 14, 15, 16: explicit colorings checked by `decide +kernel` (witnesses found by CaDiCaL; same files as `fresh-math/lean/schur1{3,4,5,6}_kernel.lean`). -/

namespace K13

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 113`. -/
def redMask : ℕ := 11389554081146225893377331882496396
def blueMask : ℕ := 5400391223550315176618682241853522
def greenMask : ℕ := 3979242129442769444125971192530464

/-- The color class of a mask, as a subset of `range 114`. -/
def cls (m : ℕ) : Finset ℕ := (Finset.range 114).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (m : ℕ) : Bool :=
  (List.range 114).all fun x => !(m.testBit x) ||
    (List.range 114).all fun y => !(m.testBit y) || !(decide (x + y < 114) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + 11 z` in the class. -/
def greenCheck (m : ℕ) : Bool :=
  (List.range 114).all fun x => !(m.testBit x) ||
    (List.range 114).all fun y => !(m.testBit y) ||
      (List.range 114).all fun z => !(m.testBit z) ||
        !(decide (x + y + 11 * z < 114) && m.testBit (x + y + 11 * z))

theorem sumFree_of_check (m : ℕ) (h : sumFreeCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, x + y ∉ cls m := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hxy
  simp only [sumFreeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · simp [hxy.1, hxy.2] at h2

theorem green_of_check (m : ℕ) (h : greenCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, ∀ z ∈ cls m, x + y + 11 * z ∉ cls m := by
  intro x hx y hy z hz hs
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hz hs
  simp only [greenCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · rcases h2 z hz.1 with h3 | h3
      · simp [hz.2] at h3
      · simp [hs.1, hs.2] at h3

theorem red_check : sumFreeCheck redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck blueMask = true := by decide +kernel
theorem green_check : greenCheck greenMask = true := by decide +kernel

theorem partition_ok : cls redMask ∪ cls blueMask ∪ cls greenMask = Finset.Icc 1 113 := by decide +kernel
theorem disj_rb : Disjoint (cls redMask) (cls blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls redMask) (cls greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls blueMask) (cls greenMask) := by decide +kernel

/-- Main result: for `k = 13` the single green test `x + y + 11 z = t` does not give the threshold
`S(3;2,2,13) = 113` (value from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_not_sufficient_13 : ¬ SingleTestSufficient 13 113 := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hS (cls redMask) (cls blueMask) (cls greenMask) partition_ok
    disj_rb disj_rg disj_bg (sumFree_of_check _ red_check) (sumFree_of_check _ blue_check)
  exact green_of_check _ green_check x hx y hy z hz (by simpa using hxyz)

end K13

namespace K14

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 122`. -/
def redMask : ℕ := 8352157331047512007515170274217071396
def blueMask : ℕ := 690784695647943076126412706507204690
def greenMask : ℕ := 1590881939583871899588873501518480520

/-- The color class of a mask, as a subset of `range 123`. -/
def cls (m : ℕ) : Finset ℕ := (Finset.range 123).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (m : ℕ) : Bool :=
  (List.range 123).all fun x => !(m.testBit x) ||
    (List.range 123).all fun y => !(m.testBit y) || !(decide (x + y < 123) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + 12 z` in the class. -/
def greenCheck (m : ℕ) : Bool :=
  (List.range 123).all fun x => !(m.testBit x) ||
    (List.range 123).all fun y => !(m.testBit y) ||
      (List.range 123).all fun z => !(m.testBit z) ||
        !(decide (x + y + 12 * z < 123) && m.testBit (x + y + 12 * z))

theorem sumFree_of_check (m : ℕ) (h : sumFreeCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, x + y ∉ cls m := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hxy
  simp only [sumFreeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · simp [hxy.1, hxy.2] at h2

theorem green_of_check (m : ℕ) (h : greenCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, ∀ z ∈ cls m, x + y + 12 * z ∉ cls m := by
  intro x hx y hy z hz hs
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hz hs
  simp only [greenCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · rcases h2 z hz.1 with h3 | h3
      · simp [hz.2] at h3
      · simp [hs.1, hs.2] at h3

theorem red_check : sumFreeCheck redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck blueMask = true := by decide +kernel
theorem green_check : greenCheck greenMask = true := by decide +kernel

theorem partition_ok : cls redMask ∪ cls blueMask ∪ cls greenMask = Finset.Icc 1 122 := by decide +kernel
theorem disj_rb : Disjoint (cls redMask) (cls blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls redMask) (cls greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls blueMask) (cls greenMask) := by decide +kernel

/-- Main result: for `k = 13` the single green test `x + y + 12 z = t` does not give the threshold
`S(3;2,2,14) = 122` (value from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_not_sufficient_14 : ¬ SingleTestSufficient 14 122 := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hS (cls redMask) (cls blueMask) (cls greenMask) partition_ok
    disj_rb disj_rg disj_bg (sumFree_of_check _ red_check) (sumFree_of_check _ blue_check)
  exact green_of_check _ green_check x hx y hy z hz (by simpa using hxyz)

end K14

namespace K15

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 131`. -/
def redMask : ℕ := 3510018842145249051695107838820672153682
def blueMask : ℕ := 526717982883854041384265183130682528140
def greenMask : ℕ := 1407781045705912322334620696956936701472

/-- The color class of a mask, as a subset of `range 132`. -/
def cls (m : ℕ) : Finset ℕ := (Finset.range 132).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (m : ℕ) : Bool :=
  (List.range 132).all fun x => !(m.testBit x) ||
    (List.range 132).all fun y => !(m.testBit y) || !(decide (x + y < 132) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + 13 z` in the class. -/
def greenCheck (m : ℕ) : Bool :=
  (List.range 132).all fun x => !(m.testBit x) ||
    (List.range 132).all fun y => !(m.testBit y) ||
      (List.range 132).all fun z => !(m.testBit z) ||
        !(decide (x + y + 13 * z < 132) && m.testBit (x + y + 13 * z))

theorem sumFree_of_check (m : ℕ) (h : sumFreeCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, x + y ∉ cls m := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hxy
  simp only [sumFreeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · simp [hxy.1, hxy.2] at h2

theorem green_of_check (m : ℕ) (h : greenCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, ∀ z ∈ cls m, x + y + 13 * z ∉ cls m := by
  intro x hx y hy z hz hs
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hz hs
  simp only [greenCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · rcases h2 z hz.1 with h3 | h3
      · simp [hz.2] at h3
      · simp [hs.1, hs.2] at h3

theorem red_check : sumFreeCheck redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck blueMask = true := by decide +kernel
theorem green_check : greenCheck greenMask = true := by decide +kernel

theorem partition_ok : cls redMask ∪ cls blueMask ∪ cls greenMask = Finset.Icc 1 131 := by decide +kernel
theorem disj_rb : Disjoint (cls redMask) (cls blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls redMask) (cls greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls blueMask) (cls greenMask) := by decide +kernel

/-- Main result: for `k = 13` the single green test `x + y + 13 z = t` does not give the threshold
`S(3;2,2,15) = 131` (value from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_not_sufficient_15 : ¬ SingleTestSufficient 15 131 := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hS (cls redMask) (cls blueMask) (cls greenMask) partition_ok
    disj_rb disj_rg disj_bg (sumFree_of_check _ red_check) (sumFree_of_check _ blue_check)
  exact green_of_check _ green_check x hx y hy z hz (by simpa using hxyz)

end K15

namespace K16

/-- Bit masks of the three color classes (bit `n` set iff `n` has that color), `1 ≤ n ≤ 139`. -/
def redMask : ℕ := 806666144540407368357583602233499753719890
def blueMask : ℕ := 539359214473066557720189982016945376072076
def greenMask : ℕ := 47771215894690020268208807790077464331808

/-- The color class of a mask, as a subset of `range 140`. -/
def cls (m : ℕ) : Finset ℕ := (Finset.range 140).filter (fun n => m.testBit n)

/-- Boolean check: no `x, y` in the class with `x + y` in the class. -/
def sumFreeCheck (m : ℕ) : Bool :=
  (List.range 140).all fun x => !(m.testBit x) ||
    (List.range 140).all fun y => !(m.testBit y) || !(decide (x + y < 140) && m.testBit (x + y))

/-- Boolean check: no `x, y, z` in the class with `x + y + 14 z` in the class. -/
def greenCheck (m : ℕ) : Bool :=
  (List.range 140).all fun x => !(m.testBit x) ||
    (List.range 140).all fun y => !(m.testBit y) ||
      (List.range 140).all fun z => !(m.testBit z) ||
        !(decide (x + y + 14 * z < 140) && m.testBit (x + y + 14 * z))

theorem sumFree_of_check (m : ℕ) (h : sumFreeCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, x + y ∉ cls m := by
  intro x hx y hy hxy
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hxy
  simp only [sumFreeCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · simp [hxy.1, hxy.2] at h2

theorem green_of_check (m : ℕ) (h : greenCheck m = true) :
    ∀ x ∈ cls m, ∀ y ∈ cls m, ∀ z ∈ cls m, x + y + 14 * z ∉ cls m := by
  intro x hx y hy z hz hs
  simp only [cls, Finset.mem_filter, Finset.mem_range] at hx hy hz hs
  simp only [greenCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h x hx.1 with h1 | h1
  · simp [hx.2] at h1
  · rcases h1 y hy.1 with h2 | h2
    · simp [hy.2] at h2
    · rcases h2 z hz.1 with h3 | h3
      · simp [hz.2] at h3
      · simp [hs.1, hs.2] at h3

theorem red_check : sumFreeCheck redMask = true := by decide +kernel
theorem blue_check : sumFreeCheck blueMask = true := by decide +kernel
theorem green_check : greenCheck greenMask = true := by decide +kernel

theorem partition_ok : cls redMask ∪ cls blueMask ∪ cls greenMask = Finset.Icc 1 139 := by decide +kernel
theorem disj_rb : Disjoint (cls redMask) (cls blueMask) := by decide +kernel
theorem disj_rg : Disjoint (cls redMask) (cls greenMask) := by decide +kernel
theorem disj_bg : Disjoint (cls blueMask) (cls greenMask) := by decide +kernel

/-- Main result: for `k = 13` the single green test `x + y + 14 z = t` does not give the threshold
`S(3;2,2,16) = 139` (value from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_not_sufficient_16 : ¬ SingleTestSufficient 16 139 := by
  intro hS
  obtain ⟨x, hx, y, hy, z, hz, hxyz⟩ := hS (cls redMask) (cls blueMask) (cls greenMask) partition_ok
    disj_rb disj_rg disj_bg (sumFree_of_check _ red_check) (sumFree_of_check _ blue_check)
  exact green_of_check _ green_check x hx y hy z hz (by simpa using hxyz)

end K16

/-- **Answer to the threshold half of the question for k ≥ 13.** For every `k ≥ 13` with
`k mod 11 ∉ {6,7,8,9}`, the single green test `x + y + (k-2) z = t` is not sufficient on `[S(3;2,2,k)]`
(value of `S(3;2,2,k)` cited from arXiv:2612.27463, Theorem 1.1). -/
theorem single_test_not_sufficient_from_13 (k : ℕ) (hk : 13 ≤ k)
    (h11 : k % 11 ≠ 6 ∧ k % 11 ≠ 7 ∧ k % 11 ≠ 8 ∧ k % 11 ≠ 9) : ¬ SingleTestSufficient k (Sval k) := by
  by_cases h21 : 21 ≤ k
  · exact SchurUniform.single_test_fails_at_threshold k h21
  have hk20 : k ≤ 20 := by omega
  interval_cases k
  · have e : Sval 13 = 113 := by decide
    rw [e]; exact K13.single_test_not_sufficient_13
  · have e : Sval 14 = 122 := by decide
    rw [e]; exact K14.single_test_not_sufficient_14
  · have e : Sval 15 = 131 := by decide
    rw [e]; exact K15.single_test_not_sufficient_15
  · have e : Sval 16 = 139 := by decide
    rw [e]; exact K16.single_test_not_sufficient_16
  all_goals omega

#print axioms SchurUniform.single_test_not_sufficient_ge21
#print axioms SchurUniform.single_test_fails_at_threshold
#print axioms single_test_not_sufficient_from_13
