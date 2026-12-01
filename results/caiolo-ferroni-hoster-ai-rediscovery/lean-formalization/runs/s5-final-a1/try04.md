```lean
import Mathlib

noncomputable section

namespace CFH17

open Module
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private instance prime17 : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev F := ZMod 17
abbrev K := GaloisField 17 4
abbrev V := K × K
abbrev Box := Submodule F V × Set K
abbrev Params := K × K × K × K

private instance enumK : Fintype K := Fintype.ofFinite _

private instance finiteSubs {k W : Type*} [Field k] [AddCommGroup W]
    [Module k W] [Finite W] : Finite (Submodule k W) :=
  Finite.of_injective (fun U : Submodule k W => (U : Set W)) SetLike.coe_injective

private theorem dimK : Module.finrank F K = 4 := by
  apply GaloisField.finrank <;> decide

private theorem cardF : Fintype.card F = 17 := ZMod.card _

private theorem cardK : Fintype.card K = 17^4 := by
  simpa only [cardF, dimK] using (Module.card_eq_pow_finrank :
    Fintype.card K = Fintype.card F ^ Module.finrank F K)

private theorem params_card : Nat.card Params = 17^16 := by
  simp only [Params, Nat.card_eq_fintype_card, Fintype.card_prod, cardK] <;> decide

def wt (x : Box) := Module.finrank F x.1 + x.2.ncard

private theorem top_dim : Module.finrank F (⊤ : Box).1 = 8 := by
  change Module.finrank F (⊤ : Submodule F (K × K)) = 8
  simp [Module.finrank_prod, dimK]

private theorem top_aux : (⊤ : Box).2.ncard = 17^4 := by
  change (Set.univ : Set K).ncard = _
  simpa [Nat.card_eq_fintype_card] using cardK

private theorem top_large : 5 < wt (⊤ : Box) := by
  rw [wt, top_dim, top_aux]
  decide

private theorem bot_weight : wt (⊥ : Box) = 0 := by
  change Module.finrank F (⊥ : Submodule F V) + (∅ : Set K).ncard = 0
  simp

private theorem wt_strict : StrictMono wt := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold wt
    omega
  · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold wt
    omega

def value (c : Params) (t : K) : K :=
  c.2.1 * t + c.2.2.1 * t ^ 17 + c.2.2.2 * t ^ 289 + c.1 * t ^ 4913

private def powerMap (i : ℕ) : K →ₗ[F] K where
  toFun t := t ^ (17 ^ i)
  map_add' x y := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ 17 i, pow_mul, ih]
      exact (frobenius K 17).map_add _ _
  map_smul' c x := by
    have hf : (algebraMap F K c) ^ 17 = algebraMap F K c := by
      rw [← map_pow]
      exact congrArg (algebraMap F K) (by simpa only [cardF] using FiniteField.pow_card c)
    have h : (algebraMap F K c) ^ (17 ^ i) = algebraMap F K c := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ 17 i, pow_mul, ih, hf]
    simp only [RingHom.id_apply, Algebra.smul_def, mul_pow, h]

private def graph (c : Params) : K →ₗ[F] V :=
  (LinearMap.id : K →ₗ[F] K).prod
    (c.2.1 • (LinearMap.id : K →ₗ[F] K) + c.2.2.1 • powerMap 1 +
      c.2.2.2 • powerMap 2 + c.1 • powerMap 3)

private theorem graph_apply (c : Params) (t : K) : graph c t = (t, value c t) := rfl

def block (c : Params) : Box := ((graph c).range, {c.1})

private theorem block_mem (c : Params) (z : V) :
    z ∈ (block c).1 ↔ z.2 = value c z.1 := by
  constructor
  · rintro ⟨t, ht⟩
    rw [← ht, graph_apply]
  · intro h
    exact ⟨z.1, Prod.ext rfl h.symm⟩

private theorem block_dim (c : Params) : Module.finrank F (block c).1 = 4 := by
  have hi : Function.Injective (graph c) := fun _ _ h => congrArg Prod.fst h
  exact (LinearEquiv.ofInjective _ hi).finrank_eq.symm.trans dimK

private theorem block_weight (c : Params) : wt (block c) = 5 := by
  change Module.finrank F (block c).1 + ({c.1} : Set K).ncard = 5
  rw [block_dim, Set.ncard_singleton]

private def poly (c : Params) : Polynomial K :=
  Polynomial.monomial 1 c.2.1 + Polynomial.monomial 17 c.2.2.1 +
    Polynomial.monomial 289 c.2.2.2 + Polynomial.monomial 4913 c.1

private theorem poly_eval (c : Params) (t : K) : (poly c).eval t = value c t := by
  simp only [poly, value, Polynomial.eval_add, Polynomial.eval_monomial, pow_one]

private theorem poly_injective : Function.Injective poly := by
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun p : Polynomial K => p.coeff 4913) h
  have hu := congrArg (fun p : Polynomial K => p.coeff 1) h
  have hv := congrArg (fun p : Polynomial K => p.coeff 17) h
  have hw := congrArg (fun p : Polynomial K => p.coeff 289) h
  norm_num [poly, Polynomial.coeff_monomial] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {c d : Params} {D : ℕ} (h : 289 ≤ D)
    (ha : 4913 ≤ D ∨ c.1 = d.1) : (poly c - poly d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1 : 1 ≠ n := by omega
  have h2 : 17 ≠ n := by omega
  have h3 : 289 ≠ n := by omega
  rcases ha with ha | ha
  · have h4 : 4913 ≠ n := by omega
    simp [poly, Polynomial.coeff_monomial, h1, h2, h3, h4]
  · simp [poly, Polynomial.coeff_monomial, h1, h2, h3, ha]

private theorem common_weight {c d : Params} (hne : c ≠ d) {x : Box}
    (hc : x ≤ block c) (hd : x ≤ block d) : wt x ≤ 3 := by
  classical
  have yc (z : x.1) : z.val.2 = value c z.val.1 := (block_mem c _).mp (hc.1 z.2)
  have yd (z : x.1) : z.val.2 = value d z.val.1 := (block_mem d _).mp (hd.1 z.2)
  let f : x.1 ↪ K :=
    ⟨fun z => z.val.1, fun z w he =>
      Subtype.ext (Prod.ext he ((yc z).trans ((congrArg (value c) he).trans (yc w).symm)))⟩
  let P := poly c - poly d
  have hp : P ≠ 0 := sub_ne_zero.mpr (fun he => hne (poly_injective he))
  have hs : Finset.univ.map f ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change (poly c - poly d).eval z.val.1 = 0
    rw [Polynomial.eval_sub, poly_eval, poly_eval, ← yc z, ← yd z, sub_self]
  have lb : 17 ^ Module.finrank F x.1 ≤ P.natDegree := calc
    _ = Fintype.card x.1 := by
      simpa only [cardF] using (Module.card_eq_pow_finrank :
        Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1).symm
    _ = (Finset.univ.map f).card := by simp
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
  have dim_le (k : ℕ) (h : P.natDegree ≤ 17 ^ k) : Module.finrank F x.1 ≤ k := by
    by_contra! hlt
    exact (not_lt_of_ge (lb.trans h)) (Nat.pow_lt_pow_right (by decide : 1 < 17) hlt)
  change Module.finrank F x.1 + x.2.ncard ≤ 3
  by_cases ha : c.1 = d.1
  · have h2 := dim_le 2 (diff_degree (D := 289) le_rfl (Or.inr ha))
    have h1 := Set.ncard_le_ncard (show x.2 ⊆ {c.1} from hc.2)
    rw [Set.ncard_singleton] at h1
    omega
  · have h3 := dim_le 3 (diff_degree (D := 4913) (by decide) (Or.inl le_rfl))
    have he : x.2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have ht₁ : t = c.1 := hc.2 ht
      have ht₂ : t = d.1 := hd.2 ht
      exact ha (ht₁.symm.trans ht₂)
    simpa only [he, Set.ncard_empty, Nat.add_zero] using h3

/- Stage 3: take the intersection closure of low flats, surviving old
hyperplanes, and coalesced blocks. -/
def Generator (x : Box) : Prop :=
  wt x < 4 ∨ (wt x = 4 ∧ ¬ ∃ c, x ≤ block c) ∨ ∃ c, x = block c

def hull (x : Box) : Box := sInf {z | Generator z ∧ x ≤ z}
abbrev Flat := {x : Box // hull x = x}

private theorem le_hull (x : Box) : x ≤ hull x := le_sInf fun _ hz => hz.2

private theorem hull_le {x z : Box} (h : Generator z) (hz : x ≤ z) : hull x ≤ z :=
  sInf_le (show z ∈ {y | Generator y ∧ x ≤ y} from ⟨h,hz⟩)

private theorem hull_mono {x y : Box} (h : x ≤ y) : hull x ≤ hull y :=
  le_sInf fun _ hz => hull_le hz.1 (h.trans hz.2)

private theorem hull_gen {x : Box} (h : Generator x) : hull x = x :=
  le_antisymm (hull_le h le_rfl) (le_hull _)

private theorem hull_idem (x : Box) : hull (hull x) = hull x :=
  le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (le_hull _)

private theorem hull_le_flat (y : Flat) {x : Box} (h : x ≤ y.val) :
    hull x ≤ y.val := (hull_mono h).trans_eq y.2

instance : Lattice Flat where
  __ := (inferInstance : PartialOrder Flat)
  sup x y := ⟨hull (x.val ⊔ y.val), hull_idem _⟩
  le_sup_left x y := (le_sup_left : x.val ≤ x.val ⊔ y.val).trans (le_hull _)
  le_sup_right x y := (le_sup_right : y.val ≤ x.val ⊔ y.val).trans (le_hull _)
  sup_le x y z hx hy := hull_le_flat z
    (sup_le (show x.val ≤ z.val from hx) (show y.val ≤ z.val from hy))
  inf x y := ⟨x.val ⊓ y.val, le_antisymm
    (le_inf (hull_le_flat x inf_le_left) (hull_le_flat y inf_le_right)) (le_hull _)⟩
  inf_le_left x y := (inf_le_left : x.val ⊓ y.val ≤ x.val)
  inf_le_right x y := (inf_le_right : x.val ⊓ y.val ≤ y.val)
  le_inf x y z hy hz := (show x.val ≤ y.val ⊓ z.val from le_inf hy hz)

private def lowFlat (x : Box) (h : wt x < 4) : Flat := ⟨x, hull_gen (Or.inl h)⟩

private def blockFlat (c : Params) : Flat :=
  ⟨block c, hull_gen (Or.inr (Or.inr ⟨c,rfl⟩))⟩

instance : BoundedOrder Flat where
  top := ⟨⊤, top_unique (le_hull _)⟩
  le_top x := (show x.val ≤ (⊤ : Box) from le_top)
  bot := lowFlat ⊥ (by rw [bot_weight]; decide)
  bot_le x := (show (⊥ : Box) ≤ x.val from bot_le)

def rk (x : Flat) : ℕ := by
  classical exact if x.val = ⊤ then 5 else min 4 (wt x.val)

private theorem rank_top : rk ⊤ = 5 := by
  classical
  exact if_pos rfl

private theorem rank_low {s : ℕ} (hs : s < 4) (x : Flat) :
    rk x = s ↔ wt x.val = s := by
  classical
  by_cases ht : x.val = ⊤
  · rw [rk, if_pos ht, ht]
    have := top_large
    omega
  · rw [rk, if_neg ht]
    omega

private theorem rank_bot : rk ⊥ = 0 := (rank_low (by decide) _).mpr bot_weight

private theorem flat_cases (x : Flat) : x.val = ⊤ ∨ Generator x.val := by
  classical
  by_cases hg : Generator x.val
  · exact Or.inr hg
  have hl : ¬ wt x.val < 4 := fun h => hg (Or.inl h)
  have above (z : Box) (hz : Generator z) (hle : x.val ≤ z) : ∃ c, z = block c := by
    rcases hz with h | h | h
    · have hm := wt_strict.monotone hle
      omega
    · by_cases he : x.val = z
      · exact (hg (he.symm ▸ (show Generator z from Or.inr (Or.inl h)))).elim
      · have hh := wt_strict (lt_of_le_of_ne hle he)
        have := h.1
        omega
    · exact h
  by_cases hex : ∃ c, x.val ≤ block c
  · obtain ⟨c,hc⟩ := hex
    have he : x.val = block c := by
      apply le_antisymm hc
      calc
        block c ≤ hull x.val := by
          apply le_sInf
          intro z hz
          obtain ⟨d,rfl⟩ := above z hz.1 hz.2
          have hcd : c = d := by
            by_contra hn
            have := common_weight hn hc hz.2
            omega
          rw [hcd]
        _ = x.val := x.2
    exact Or.inr (Or.inr (Or.inr ⟨c,he⟩))
  · left
    apply top_unique
    calc
      ⊤ ≤ hull x.val := by
        apply le_sInf
        intro z hz
        obtain ⟨c,rfl⟩ := above z hz.1 hz.2
        exact (hex ⟨c,hz.2⟩).elim
      _ = x.val := x.2

private theorem rank_block (c : Params) : rk (blockFlat c) = 4 := by
  classical
  have hn : (blockFlat c).val ≠ ⊤ := by
    intro he
    have h : wt (block c) = wt ⊤ := congrArg wt he
    rw [block_weight] at h
    have := top_large
    omega
  simp only [rk, if_neg hn]
  change min 4 (wt (block c)) = 4
  rw [block_weight]
  decide

private theorem four_iff (x : Flat) : rk x = 4 ↔
    (wt x.val = 4 ∧ ¬ ∃ c, x.val ≤ block c) ∨ ∃ c, x.val = block c := by
  classical
  constructor
  · intro hx
    rcases flat_cases x with ht | hl | ho | hb
    · simp [rk, ht] at hx
    · have hh := (rank_low hl x).mpr rfl
      omega
    · exact Or.inl ho
    · exact Or.inr hb
  · rintro (⟨hw,_⟩ | ⟨c,hc⟩)
    · have hn : x.val ≠ ⊤ := by
        intro he
        rw [he] at hw
        have := top_large
        omega
      simp [rk, hn, hw]
    · have he : x = blockFlat c := Subtype.ext hc
      rw [he, rank_block]

theorem rank_strict : StrictMono rk := by
  classical
  intro x y hxy
  have hx : x.val ≠ ⊤ := fun he => hxy.not_ge (show y.val ≤ x.val by rw [he]; exact le_top)
  by_cases hy : y.val = ⊤
  · simp only [rk, if_neg hx, if_pos hy]
    omega
  have hlt := wt_strict (show x.val < y.val from hxy)
  have small : wt x.val < 4 := by
    rcases flat_cases y with ht | hl | ⟨ho,_⟩ | ⟨c,hc⟩
    · contradiction
    · omega
    · omega
    · have hxb : x.val ≤ block c := (show x.val ≤ y.val from hxy.le).trans_eq hc
      rcases flat_cases x with ht | hl | ⟨_,hn⟩ | ⟨d,hd⟩
      · contradiction
      · exact hl
      · exact (hn ⟨c,hxb⟩).elim
      · rw [hd, hc, block_weight, block_weight] at hlt
        omega
  simp only [rk, if_neg hx, if_neg hy]
  omega

/- Count independent tuples by successive extension and by final span. -/
private theorem uniform_card {I : Type*} [Finite I] (D : I → Type*)
    [∀ i, Finite (D i)] (a : ℕ) (h : ∀ i, Nat.card (D i) = a) :
    Nat.card (Σ i, D i) = Nat.card I * a := by
  classical
  letI : Fintype I := Fintype.ofFinite _
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card] at h ⊢
  simp [Fintype.card_sigma, h]

private theorem complement_count {I : Type*} [Finite I] (p : I → Prop) :
    Nat.card {i // ¬ p i} = Nat.card I - Nat.card {i // p i} := by
  classical
  let e : ({i // p i} ⊕ {i // ¬ p i}) ≃ I :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun i => if h : p i then .inl ⟨i,h⟩ else .inr ⟨i,h⟩
      left_inv := by rintro (⟨i,h⟩ | ⟨i,h⟩) <;> simp [h]
      right_inv := by intro i; by_cases h : p i <;> simp [h] }
  have he := Nat.card_congr e
  rw [Nat.card_sum] at he
  omega

def draws (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, r => (q^d - q^r) * draws q d k (r+1)

def gauss (q d k : ℕ) := draws q d k 0 / draws q k k 0

private theorem draws_pos {q : ℕ} (hq : 1 < q) (d k r : ℕ) (h : r+k ≤ d) :
    0 < draws q d k r := by
  induction k generalizing r with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    exact Nat.mul_pos
      (Nat.sub_pos_of_lt ((pow_right_strictMono₀ hq) (show r < d by omega)))
      (ih (r+1) (by omega))

section Subspaces

universe u

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]

abbrev SubBelow (H : Submodule k W) (i : ℕ) :=
  {U : Submodule k W // U ≤ H ∧ Module.finrank k U = i}

private def grow (U : Submodule k W) (v : W) := U ⊔ Submodule.span k {v}

private theorem grow_le {U H : Submodule k W} (h : U ≤ H) {v : W} (hv : v ∈ H) :
    grow U v ≤ H := by
  refine sup_le h (Submodule.span_le.mpr ?_)
  intro x hx
  exact (show x = v from hx).symm ▸ hv

private theorem grow_dim [FiniteDimensional k W] {U : Submodule k W} {v : W}
    (hv : v ∉ U) : Module.finrank k (grow U v) = Module.finrank k U + 1 := by
  classical
  let T : Submodule k W := Submodule.span k {v}
  have hv0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  have hT : Module.finrank k T = 1 := finrank_span_singleton hv0
  have hI : U ⊓ T = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro x hx
    have hu : x ∈ U := hx.1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (show x ∈ Submodule.span k ({v} : Set W) from hx.2)
    have he : a • v = x := ha
    by_cases h : a = 0
    · have hx0 : x = 0 := by simpa only [h, zero_smul] using he.symm
      exact hx0.symm ▸ (⊥ : Submodule k W).zero_mem
    · rw [← he] at hu
      exact (hv (by simpa [smul_smul, h] using U.smul_mem a⁻¹ hu)).elim
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U T
  rw [hI, hT] at hd
  change Module.finrank k ↥(U ⊔ T : Submodule k W) = Module.finrank k U + 1
  simpa only [finrank_bot, Nat.add_zero] using hd

private def Tuples (W : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => W × Tuples W n

private instance [Finite W] (n : ℕ) : Finite (Tuples W n) := by
  induction n with
  | zero => change Finite PUnit; infer_instance
  | succ n ih =>
    letI : Finite (Tuples W n) := ih
    change Finite (W × Tuples W n)
    infer_instance

private def finish : (n : ℕ) → Submodule k W → Tuples W n → Submodule k W
  | 0, U, _ => U
  | n+1, U, l => finish n (grow U l.1) l.2

private def good : (n : ℕ) → Submodule k W → Tuples W n → Prop
  | 0, _, _ => True
  | n+1, U, l => l.1 ∉ U ∧ good n (grow U l.1) l.2

private theorem le_finish : ∀ (n : ℕ) (U : Submodule k W) (l : Tuples W n),
    U ≤ finish n U l
  | 0, _, _ => le_rfl
  | n+1, U, l =>
    (show U ≤ grow U l.1 from le_sup_left).trans (le_finish n _ l.2)

private theorem finish_dim [FiniteDimensional k W] :
    ∀ (n : ℕ) (U : Submodule k W) (l : Tuples W n), good n U l →
      Module.finrank k (finish n U l) = Module.finrank k U + n
  | 0, U, _, _ => (Nat.add_zero _).symm
  | n+1, U, l, h => by
    change Module.finrank k (finish n (grow U l.1) l.2) = _
    rw [finish_dim n _ _ h.2, grow_dim h.1]
    omega

private abbrev Words (n : ℕ) (U H : Submodule k W) :=
  {l : Tuples W n // good n U l ∧ finish n U l ≤ H}

private def wordCons (n : ℕ) (U H : Submodule k W) :
    (Σ v : {v : W // v ∈ H ∧ v ∉ U}, Words n (grow U v.val) H) ≃ Words (n+1) U H where
  toFun w := ⟨(w.1.val,w.2.val), ⟨w.1.2.2,w.2.2.1⟩, w.2.2.2⟩
  invFun w := by
    have hv : w.val.1 ∈ grow U w.val.1 :=
      (show Submodule.span k {w.val.1} ≤ grow U w.val.1 from le_sup_right)
        (Submodule.subset_span (by simp))
    have hle : grow U w.val.1 ≤ H := (le_finish n _ w.val.2).trans w.2.2
    exact ⟨⟨w.val.1, hle hv, w.2.1.1⟩, w.val.2, w.2.1.2, w.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype k] [Fintype W] [FiniteDimensional k W]

private theorem vector_choices {U H : Submodule k W} (h : U ≤ H) :
    Nat.card {v : W // v ∈ H ∧ v ∉ U} =
      Fintype.card k ^ Module.finrank k H - Fintype.card k ^ Module.finrank k U := by
  classical
  let p : H → Prop := fun v => v.val ∈ U
  let e : {v : W // v ∈ H ∧ v ∉ U} ≃ {v : H // ¬ p v} :=
    { toFun := fun v => ⟨⟨v.val,v.2.1⟩,v.2.2⟩
      invFun := fun v => ⟨v.val.val,v.val.2,v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  let eU : {v : H // p v} ≃ U :=
    { toFun := fun v => ⟨v.val.val,v.2⟩
      invFun := fun v => ⟨⟨v.val,h v.2⟩,v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have hc (Z : Submodule k W) : Nat.card Z = Fintype.card k ^ Module.finrank k Z := by
    rw [Nat.card_eq_fintype_card]
    exact Module.card_eq_pow_finrank
  rw [Nat.card_congr e, complement_count p, Nat.card_congr eU, hc H, hc U]

private theorem word_card (n : ℕ) (U H : Submodule k W) (h : U ≤ H) :
    Nat.card (Words n U H) =
      draws (Fintype.card k) (Module.finrank k H) n (Module.finrank k U) := by
  induction n generalizing U with
  | zero =>
    let e : Words 0 U H ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨PUnit.unit, trivial, h⟩
        left_inv := by rintro ⟨⟨⟩,_⟩; rfl
        right_inv _ := rfl }
    simpa [draws] using Nat.card_congr e
  | succ n ih =>
    let a := draws (Fintype.card k) (Module.finrank k H) n (Module.finrank k U + 1)
    calc
      _ = Nat.card (Σ v : {v : W // v ∈ H ∧ v ∉ U}, Words n (grow U v.val) H) :=
        (Nat.card_congr (wordCons n U H)).symm
      _ = Nat.card {v : W // v ∈ H ∧ v ∉ U} * a := uniform_card _ _ (by
        intro v
        have hh := ih (grow U v.val) (grow_le h v.2.1)
        rw [grow_dim v.2.2] at hh
        exact hh)
      _ = _ := by simp only [vector_choices h, draws, a]

private def wordPartition (n : ℕ) (H : Submodule k W) :
    (Σ S : SubBelow H n, Words n ⊥ S.val) ≃ Words n ⊥ H where
  toFun w := ⟨w.2.val, w.2.2.1, w.2.2.2.trans w.1.2.1⟩
  invFun w :=
    ⟨⟨finish n (⊥ : Submodule k W) w.val, w.2.2, by
        simpa using finish_dim n (⊥ : Submodule k W) w.val w.2.1⟩,
      ⟨w.val, w.2.1, le_rfl⟩⟩
  left_inv := by
    rintro ⟨⟨S,hSH,hS⟩, ⟨l,hl,he⟩⟩
    have hd : Module.finrank k (finish n (⊥ : Submodule k W) l) = n := by
      simpa using finish_dim n (⊥ : Submodule k W) l hl
    have eqS : finish n (⊥ : Submodule k W) l = S :=
      Submodule.eq_of_le_of_finrank_le he (by omega)
    subst S
    rfl
  right_inv _ := rfl

private theorem subspace_count (H : Submodule k W) (n : ℕ) :
    Nat.card (SubBelow H n) = gauss (Fintype.card k) (Module.finrank k H) n := by
  let q := Fintype.card k
  have hc : Nat.card (SubBelow H n) * draws q n n 0 =
      draws q (Module.finrank k H) n 0 := calc
    _ = Nat.card (Σ S : SubBelow H n, Words n ⊥ S.val) :=
      (uniform_card _ _ (fun S : SubBelow H n => by
        simpa [q, S.2.2] using word_card n (⊥ : Submodule k W) S.val bot_le)).symm
    _ = Nat.card (Words n ⊥ H) := Nat.card_congr (wordPartition n H)
    _ = _ := by simpa [q] using word_card n (⊥ : Submodule k W) H bot_le
  change Nat.card (SubBelow H n) = draws q (Module.finrank k H) n 0 / draws q n n 0
  rw [← hc, Nat.mul_div_cancel _ (draws_pos Fintype.one_lt_card n n 0 (by omega))]

end Subspaces

private def binom (n k : ℕ) := n.descFactorial k / k.factorial

private theorem choose_fast (n k : ℕ) : n.choose k = binom n k :=
  Nat.choose_eq_descFactorial_div_factorial ..

private def members (s : Set K) : Finset K := by classical exact s.toFinset

@[simp] private theorem mem_members {s : Set K} {x : K} : x ∈ members s ↔ x ∈ s := by
  classical simp [members]

private theorem coe_members (s : Set K) : (members s : Set K) = s :=
  Set.ext fun _ => mem_members

private theorem members_coe (s : Finset K) : members (s : Set K) = s :=
  Finset.ext fun _ => mem_members

private theorem members_card (s : Set K) : (members s).card = s.ncard :=
  (Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard (coe_members s))

private theorem subset_count (s : Set K) (j : ℕ) :
    Nat.card {t : Set K // t ⊆ s ∧ t.ncard = j} = binom s.ncard j := by
  classical
  let S := (members s).powersetCard j
  let e : {t : Set K // t ⊆ s ∧ t.ncard = j} ≃ ↥S :=
    { toFun := fun t => ⟨members t.val, Finset.mem_powersetCard.mpr
        ⟨fun _ h => mem_members.mpr (t.2.1 (mem_members.mp h)),
          (members_card _).trans t.2.2⟩⟩
      invFun := fun b => by
        have hb := Finset.mem_powersetCard.mp (show b.val ∈ (members s).powersetCard j from b.2)
        exact ⟨(b.val : Set K), fun _ h => mem_members.mp (hb.1 h),
          (Set.ncard_coe_finset _).trans hb.2⟩
      left_inv := fun t => Subtype.ext (coe_members _)
      right_inv := fun b => Subtype.ext (members_coe _) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    show S = (members s).powersetCard j from rfl, Finset.card_powersetCard,
    members_card, choose_fast]

abbrev Layer {P : Type*} [Preorder P] (r : P → ℕ) (z : P) (i : ℕ) :=
  {x : P // x ≤ z ∧ r x = i}

private instance layerFintype {P : Type*} [Preorder P] [Finite P]
    (r : P → ℕ) (z : P) (i : ℕ) : Fintype (Layer r z i) :=
  Fintype.ofFinite _

def pick {P A : Type*} [Preorder P] [Finite P] [AddCommMonoid A]
    (r : P → ℕ) (i : ℕ) (f : P → A) (z : P) : A :=
  ∑ x : Layer r z i, f x.val

def flags {P : Type*} [Preorder P] [Finite P] (r : P → ℕ) :
    List ℕ → P → ℕ
  | [] => 1
  | i :: s => pick r i (flags r s)

private theorem grouped {P I : Type*} [Preorder P] [Finite P] [Fintype I]
    {r : P → ℕ} {z : P} {s : ℕ} {rs : List ℕ}
    {D : I → Type*} [∀ i, Finite (D i)]
    (e : (Σ i, D i) ≃ Layer r z s) (a : I → ℕ)
    (ha : ∀ i (b : D i), flags r rs (e ⟨i,b⟩).val = a i) :
    flags r (s :: rs) z = ∑ i, Nat.card (D i) * a i := by
  classical
  letI (i : I) : Fintype (D i) := Fintype.ofFinite _
  change (∑ x : Layer r z s, flags r rs x.val) = _
  calc
    _ = ∑ x : Σ i, D i, flags r rs (e x).val :=
      (e.sum_comp (fun l : Layer r z s => flags r rs l.val)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ _b : D i, a i := Finset.sum_congr rfl fun b _ => ha i b
        _ = _ := by simp [Nat.card_eq_fintype_card]

def ways : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 1
  | s :: rs, d, t =>
    ∑ i : Fin (s+1), gauss 17 d i.val * binom t (s-i.val) * ways rs i.val (s-i.val)

abbrev Cell (i j : ℕ) := {x : Box // Module.finrank F x.1 = i ∧ x.2.ncard = j}
abbrev Below (z : Box) (i j : ℕ) := {x : Cell i j // x.val ≤ z}

private theorem below_count (z : Box) (i j : ℕ) :
    Nat.card (Below z i j) = gauss 17 (Module.finrank F z.1) i * binom z.2.ncard j := by
  let e : Below z i j ≃ SubBelow z.1 i × {A : Set K // A ⊆ z.2 ∧ A.ncard = j} :=
    { toFun := fun x => (⟨x.val.val.1, x.2.1, x.val.2.1⟩, ⟨x.val.val.2, x.2.2, x.val.2.2⟩)
      invFun := fun ⟨U,A⟩ => ⟨⟨(U.val,A.val), U.2.2, A.2.2⟩, U.2.1, A.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_prod, subspace_count, subset_count, ZMod.card]

private def lowLayer {s : ℕ} (hs : s < 4) (z : Flat) :
    (Σ i : Fin (s+1), Below z.val i (s-i.val)) ≃ Layer rk z s where
  toFun b :=
    let x := b.2.val.val
    have hw : wt x = s := by
      change Module.finrank F b.2.val.val.1 + b.2.val.val.2.ncard = s
      rw [b.2.val.2.1, b.2.val.2.2]
      have := b.1.isLt
      omega
    let y := lowFlat x (hw.trans_lt hs)
    ⟨y, b.2.2, (rank_low hs y).mpr hw⟩
  invFun l := by
    let x := l.val.val
    have hw : Module.finrank F x.1 + x.2.ncard = s := (rank_low hs l.val).mp l.2.2
    exact ⟨⟨Module.finrank F x.1, by omega⟩, ⟨x,rfl,by dsimp only; omega⟩, l.2.1⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩, ⟨x,hU,hA⟩, hle⟩
    change Module.finrank F x.1 = i at hU
    subst i
    rfl
  right_inv _ := rfl

private theorem prefix_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) (z : Flat) :
    flags rk rs z = ways rs (Module.finrank F z.val.1) z.val.2.ncard := by
  induction rs generalizing z with
  | nil => rfl
  | cons s rs ih =>
    have hs := hr s (by simp)
    have ht : ∀ t ∈ rs, t < 4 := fun t h => hr t (List.mem_cons_of_mem _ h)
    let e := lowLayer hs z
    calc
      _ = ∑ i : Fin (s+1), Nat.card (Below z.val i (s-i.val)) * ways rs i (s-i.val) := by
        apply grouped e
        intro i b
        have hU : Module.finrank F (e ⟨i,b⟩).val.val.1 = i.val := b.val.2.1
        have hA : (e ⟨i,b⟩).val.val.2.ncard = s-i.val := b.val.2.2
        exact (ih ht _).trans (congrArg₂ (ways rs) hU hA)
      _ = _ := by simp only [ways, below_count]

theorem low_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rk rs ⊤ = ways rs 8 (17^4) :=
  (prefix_count rs hr ⊤).trans (congrArg₂ (ways rs) top_dim top_aux)

private def capturedEquiv (i j : ℕ) (hij : i+j = 4) :
    (Σ c : Params, Below (block c) i j) ≃ {x : Cell i j // ∃ c, x.val ≤ block c} := by
  let f : (Σ c : Params, Below (block c) i j) → {x : Cell i j // ∃ c, x.val ≤ block c} :=
    fun s => ⟨s.2.val, s.1, s.2.2⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨c,x,hx⟩ ⟨d,y,hy⟩ he
    have ex : x = y := congrArg Subtype.val he
    subst y
    have ec : c = d := by
      by_contra hn
      have hh := common_weight hn hx hy
      rw [wt, x.2.1, x.2.2, hij] at hh
      omega
    subst d
    rfl
  · rintro ⟨x,c,hc⟩
    exact ⟨⟨c,x,hc⟩,rfl⟩

abbrev Old (i j : ℕ) := {x : Cell i j // ¬ ∃ c, x.val ≤ block c}

private def oldWays (i j : ℕ) : ℕ :=
  gauss 17 8 i * binom (17^4) j - 17^16 * (gauss 17 4 i * binom 1 j)

private theorem old_count (i j : ℕ) (hij : i+j = 4) :
    Nat.card (Old i j) = oldWays i j := by
  let e : Cell i j ≃ Below (⊤ : Box) i j :=
    { toFun := fun x => ⟨x,le_top⟩
      invFun := Subtype.val
      left_inv _ := rfl
      right_inv _ := rfl }
  have h := (Nat.card_congr e).trans (below_count (⊤ : Box) i j)
  rw [top_dim, top_aux] at h
  have bad : Nat.card {x : Cell i j // ∃ c, x.val ≤ block c} =
      17^16 * (gauss 17 4 i * binom 1 j) := by
    rw [← Nat.card_congr (capturedEquiv i j hij), ← params_card]
    apply uniform_card
    intro c
    rw [below_count, block_dim]
    change _ * binom ({c.1} : Set K).ncard j = _
    rw [Set.ncard_singleton]
  exact (complement_count (fun x : Cell i j => ∃ c, x.val ≤ block c)).trans
    (by rw [h,bad] <;> rfl)

private abbrev Row : Option (Fin 5) → Type
  | none => Params
  | some i => Old i (4-i.val)

private def headMap : (Σ k, Row k) → Layer rk ⊤ 4
  | ⟨none,c⟩ => ⟨blockFlat c,le_top,rank_block c⟩
  | ⟨some i,x⟩ => by
    have hw : wt x.val.val = 4 := by
      rw [wt, x.val.2.1, x.val.2.2]
      have := i.isLt
      omega
    let y : Flat := ⟨x.val.val,hull_gen (Or.inr (Or.inl ⟨hw,x.2⟩))⟩
    exact ⟨y,le_top,(four_iff y).mpr (Or.inl ⟨hw,x.2⟩)⟩

private def headEquiv : (Σ k, Row k) ≃ Layer rk ⊤ 4 := by
  apply Equiv.ofBijective headMap
  constructor
  · rintro ⟨k,x⟩ ⟨l,y⟩ he
    have hv := congrArg (fun h : Layer rk ⊤ 4 => h.val.val) he
    cases k with
    | none =>
      cases l with
      | none =>
        change block x = block y at hv
        have hxy : x = y := by
          by_contra hn
          have h := common_weight hn (le_refl (block x)) hv.le
          rw [block_weight] at h
          omega
        exact congrArg (fun c : Params => Sigma.mk (β := Row) none c) hxy
      | some j =>
        change block x = y.val.val at hv
        exact (y.2 ⟨x,hv.symm.le⟩).elim
    | some i =>
      cases l with
      | none =>
        change x.val.val = block y at hv
        exact (x.2 ⟨y,hv.le⟩).elim
      | some j =>
        change x.val.val = y.val.val at hv
        have hij : i = j := Fin.ext <| x.val.2.1.symm.trans
          ((congrArg (fun z : Box => Module.finrank F z.1) hv).trans y.val.2.1)
        subst j
        exact congrArg (fun b : Old i (4-i.val) => Sigma.mk (β := Row) (some i) b)
          (Subtype.ext (Subtype.ext hv))
  · rintro ⟨x,_,hr⟩
    rcases (four_iff x).mp hr with ⟨hw,hn⟩ | ⟨c,hc⟩
    · change Module.finrank F x.val.1 + x.val.2.ncard = 4 at hw
      let i : Fin 5 := ⟨Module.finrank F x.val.1, by omega⟩
      let b : Old i (4-i.val) := ⟨⟨x.val,rfl,by dsimp [i]; omega⟩,hn⟩
      exact ⟨⟨some i,b⟩,Subtype.ext (Subtype.ext rfl)⟩
    · exact ⟨⟨none,c⟩,Subtype.ext (Subtype.ext hc.symm)⟩

private def highWays (rs : List ℕ) : ℕ :=
  17^16 * ways rs 4 1 + ∑ i : Fin 5, oldWays i (4-i.val) * ways rs i (4-i.val)

theorem hyperplane_flag_count (rs : List ℕ) (hr : ∀ i ∈ rs, i < 4) :
    flags rk (4 :: rs) ⊤ = highWays rs := by
  classical
  letI (k : Option (Fin 5)) : Finite (Row k) := by
    cases k <;> dsimp only [Row] <;> infer_instance
  let a : Option (Fin 5) → ℕ := fun
    | none => ways rs 4 1
    | some i => ways rs i (4-i.val)
  have h := grouped (rs := rs) headEquiv a (by
    intro k b
    have H := prefix_count rs hr (headEquiv ⟨k,b⟩).val
    cases k with
    | none =>
      change Params at b
      have hU : Module.finrank F (headEquiv ⟨none,b⟩).val.val.1 = 4 := block_dim b
      have hA : (headEquiv ⟨none,b⟩).val.val.2.ncard = 1 := Set.ncard_singleton b.1
      exact H.trans (congrArg₂ (ways rs) hU hA)
    | some i =>
      have hU : Module.finrank F (headEquiv ⟨some i,b⟩).val.val.1 = i.val := b.val.2.1
      have hA : (headEquiv ⟨some i,b⟩).val.val.2.ncard = 4-i.val := b.val.2.2
      exact H.trans (congrArg₂ (ways rs) hU hA))
  have hn : Nat.card (Row none) = 17^16 := params_card
  have hs (i : Fin 5) : Nat.card (Row (some i)) = oldWays i (4-i.val) :=
    old_count i (4-i.val) (by have := i.isLt; omega)
  simpa only [Fintype.sum_option, hn, hs, a, highWays, Nat.add_comm] using h

def ie {A : Type*} [Sub A] : List ℕ → (List ℕ → A) → A
  | [], f => f []
  | i :: s, f => ie s (fun t => f (i :: t)) - ie s f

structure Gamma where
  a : ℤ
  b : ℤ
  c : ℤ

def gamma (f : List ℕ → ℤ) : Gamma :=
  ⟨ie [4,3,2,1] f, ie [4,3,2] f + ie [4,3,1] f + ie [4,2,1] f,
    ie [4,2] f⟩

def Gamma.disc (g : Gamma) : ℤ := g.b^2 - 4*g.a*g.c

abbrev Pol := Polynomial ℤ
local notation "X₀" => (Polynomial.X : Pol)

def Gamma.expand (g : Gamma) : Pol :=
  Polynomial.C g.a * (1+X₀)^4 +
  Polynomial.C g.b * X₀ * (1+X₀)^2 + Polynomial.C g.c * X₀^2

/- The stage-2 incidence inverse is independent of the flag census. -/
section Polynomial

variable {P : Type*} [PartialOrder P] [Finite P] [BoundedOrder P]

abbrev Vals (P : Type*) := P → Pol

private def L (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P where
  toFun := pick r i
  map_add' f g := by funext z; simp [pick, Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    change (∑ x : Layer r z i, c * f x.val) = c * ∑ x : Layer r z i, f x.val
    rw [Finset.mul_sum]

private def seed (z : P) : Pol := by classical exact if z = ⊥ then 1 else 0

private def input : ℕ → Vals P
  | 0 => seed
  | _ + 1 => 0

private def advance (r : P → ℕ) (i : ℕ) (s : Vals P × Vals P) (y : Vals P) :
    Vals P × Vals P :=
  let v := s.1 + L r i (y - s.1)
  ((-X₀) • v, v - s.2)

private def write (r : P → ℕ) (b : ℕ → Vals P) : ℕ → Vals P × Vals P
  | 0 => (0,0)
  | i + 1 =>
    let s := write r b i
    advance r i s (b i + s.2)

def dualChow (r : P → ℕ) : Pol :=
  input (P := P) (r ⊤) ⊤ + (write r (input (P := P)) (r ⊤)).2 ⊤

private theorem ie_map {A B : Type*} [Sub A] [Sub B] (g : A → B)
    (hg : ∀ a b, g (a - b) = g a - g b) (s : List ℕ) (f : List ℕ → A) :
    g (ie s f) = ie s (fun t => g (f t)) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => simp only [ie, hg, ih]

private def word (r : P → ℕ) (s : List ℕ) (z : P) : Pol :=
  Polynomial.C (flags r s z : ℤ)

private theorem word_cons (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    word r (i :: s) = L r i (word r s) := by
  funext z
  change Polynomial.C ((∑ x : Layer r z i, flags r s x.val : ℕ) : ℤ) =
    ∑ x : Layer r z i, Polynomial.C (flags r s x.val : ℤ)
  rw [Nat.cast_sum, map_sum]

private def B (r : P → ℕ) (s : List ℕ) : Vals P := ie s (word r)

private def mark (r : P → ℕ) (i : ℕ) : Vals P →ₗ[Pol] Vals P :=
  L r i - LinearMap.id

private theorem mark_B (r : P → ℕ) (i : ℕ) (s : List ℕ) :
    mark r i (B r s) = B r (i :: s) := by
  change L r i (ie s (word r)) - ie s (word r) =
    ie s (fun t => word r (i :: t)) - ie s (word r)
  rw [ie_map (L r i) (fun a b => map_sub _ a b)]
  simp only [word_cons]

private theorem B_at (r : P → ℕ) (s : List ℕ) (z : P) :
    B r s z = Polynomial.C (ie s (fun t => (flags r t z : ℤ))) := by
  have e := ie_map (fun f : Vals P => f z) (fun _ _ => rfl) s (word r)
  have c := ie_map (fun a : ℤ => (Polynomial.C a : Pol))
    (fun a b => map_sub _ a b) s (fun t => (flags r t z : ℤ))
  exact e.trans c.symm

private theorem initial_layer (r : P → ℕ) (h : r ⊥ = 0) :
    L r 0 seed = B r [] := by
  classical
  funext z
  let b : Layer r z 0 := ⟨⊥, bot_le, h⟩
  change (∑ x : Layer r z 0, seed x.val) = Polynomial.C (1 : ℤ)
  rw [Finset.sum_eq_single b]
  · simp [seed, b]
  · intro x _ hx
    have hn : x.val ≠ ⊥ := fun he => hx (Subtype.ext he)
    simp [seed, hn]
  · simp

private def pair (r : P → ℕ) : ℕ → Vals P × Vals P
  | 0 => (B r [], 0)
  | n + 1 =>
    let s := pair r n
    (mark r (n+1) ((1 + X₀) • s.1 + X₀ • s.2), s.1)

private theorem registers (r : P → ℕ) (h : r ⊥ = 0) (n : ℕ) :
    write r input (n+1) =
      ((-X₀) • ((pair r n).1 + (pair r n).2), (pair r n).1) := by
  induction n with
  | zero => simp [write, input, advance, pair, initial_layer r h]
  | succ n ih =>
    let p := (pair r n).1
    let q := (pair r n).2
    let v := (1 + X₀) • p + X₀ • q
    have hv : p - (-X₀) • (p + q) = v := by
      funext t
      change p t - (-X₀) * (p t + q t) = (1 + X₀) * p t + X₀ * q t
      ring
    rw [write, ih]
    change advance r (n+1) ((-X₀) • (p+q), p) (0+p) =
      ((-X₀) • (mark r (n+1) v + p), mark r (n+1) v)
    simp only [advance, zero_add, hv]
    change ((-X₀) • ((-X₀) • (p+q) + L r (n+1) v),
        (-X₀) • (p+q) + L r (n+1) v - p) =
      ((-X₀) • ((L r (n+1) v - v) + p), L r (n+1) v - v)
    rw [← hv]
    apply Prod.ext
    · apply congrArg (fun u : Vals P => (-X₀) • u)
      abel
    · abel

theorem rankFive (r : P → ℕ) (hb : r ⊥ = 0) (ht : r ⊤ = 5) :
    dualChow r = (gamma (fun s => (flags r s ⊤ : ℤ))).expand := by
  unfold dualChow
  rw [ht, registers r hb 4]
  simp only [input, Pi.zero_apply, zero_add, pair, smul_zero, add_zero,
    map_add, map_smul, mark_B, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    B_at, Gamma.expand, gamma] <;> ring

end Polynomial

def actual (s : List ℕ) : ℤ := flags rk s ⊤

theorem lattice_certificate :
    dualChow rk = (gamma actual).expand ∧ (gamma actual).disc < 0 := by
  refine ⟨rankFive rk rank_bot rank_top, ?_⟩
  have lo (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual s = (ways s 8 (17^4) : ℤ) :=
    congrArg Int.ofNat (low_flag_count s (by simpa using hs))
  have hi (s : List ℕ) (hs : s.all (fun i => decide (i < 4)) = true) :
      actual (4 :: s) = (highWays s : ℤ) :=
    congrArg Int.ofNat (hyperplane_flag_count s (by simpa using hs))
  simp (disch := decide) only [Gamma.disc, gamma, ie, hi, lo]
  decide +kernel

/-- Geometric points are lines in the ambient vector space; auxiliary
points occupy the disjoint field summand. -/
abbrev Ground (k T : Type*) [Field k] [Field T] [Algebra k T] :=
  {U : Submodule k (T × T) // Module.finrank k U = 1} ⊕ T

abbrev E17 := Ground F K

private instance enumGround : Fintype E17 := Fintype.ofFinite _

private def atomBox : E17 → Box
  | .inl U => (U.val, ∅)
  | .inr a => (⊥, {a})

private def points (x : Box) : Set E17 := {p | atomBox p ≤ x}

private theorem points_le {x y : Box} : points x ⊆ points y ↔ x ≤ y := by
  constructor
  · intro h
    constructor
    · intro v hv
      by_cases h0 : v = 0
      · simpa [h0] using y.1.zero_mem
      have hd : Module.finrank F (Submodule.span F ({v} : Set V)) = 1 :=
        finrank_span_singleton h0
      let U : {U : Submodule F V // Module.finrank F U = 1} :=
        ⟨Submodule.span F {v}, hd⟩
      have hU : U.val ≤ x.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
      have hp : Sum.inl U ∈ points x := ⟨hU, Set.empty_subset _⟩
      have hy : U.val ≤ y.1 := (show atomBox (.inl U) ≤ y from h hp).1
      exact hy (Submodule.subset_span (Set.mem_singleton v))
    · intro a ha
      have hp : Sum.inr a ∈ points x := ⟨bot_le, Set.singleton_subset_iff.mpr ha⟩
      exact (show atomBox (.inr a) ≤ y from h hp).2 (Set.mem_singleton a)
  · intro h p hp
    exact (show atomBox p ≤ x from hp).trans h

private def spanBox (S : Set E17) : Box := sSup (atomBox '' S)

private theorem span_le_points {S : Set E17} {x : Box} :
    spanBox S ≤ x ↔ S ⊆ points x := by
  constructor
  · intro h p hp
    exact (le_sSup (show atomBox p ∈ atomBox '' S from ⟨p,hp,rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨p,hp,rfl⟩
    exact h hp

private def close (S : Set E17) : Flat := ⟨hull (spanBox S), hull_idem _⟩

private theorem close_le {S : Set E17} {x : Flat} : close S ≤ x ↔ S ⊆ points x.val := by
  constructor
  · intro h
    exact span_le_points.mp ((le_hull _).trans (show (close S).val ≤ x.val from h))
  · intro h
    exact (hull_mono (span_le_points.mpr h)).trans_eq x.property

private theorem contained (S : Set E17) : S ⊆ points (close S).val := close_le.mp le_rfl

private theorem close_points (x : Flat) : close (points x.val) = x :=
  le_antisymm (close_le.mpr (fun _ h => h)) (points_le.mp (contained _))

private theorem close_mono {S T : Set E17} (h : S ⊆ T) : close S ≤ close T :=
  close_le.mpr (h.trans (contained _))

private theorem close_empty : close ∅ = ⊥ := bot_unique (close_le.mpr (Set.empty_subset _))

private theorem close_univ : close Set.univ = ⊤ :=
  top_unique (points_le.mp ((Set.subset_univ _).trans (contained _)))

private def R (S : Set E17) := rk (close S)

private theorem R_mono {S T : Set E17} (h : S ⊆ T) : R S ≤ R T :=
  rank_strict.monotone (close_mono h)

private theorem R_empty : R ∅ = 0 := by rw [R, close_empty, rank_bot]

private theorem small_upper (y : Box) (hw : wt y ≤ 4) :
    ∃ z : Flat, y ≤ z.val ∧ rk z ≤ wt y := by
  classical
  rcases lt_or_eq_of_le hw with hl | he
  · let z := lowFlat y hl
    exact ⟨z,le_rfl,((rank_low hl z).mpr rfl).le⟩
  by_cases hc : ∃ c, y ≤ block c
  · obtain ⟨c,hc⟩ := hc
    exact ⟨blockFlat c,hc,(rank_block c).le.trans he.ge⟩
  · let z : Flat := ⟨y,hull_gen (Or.inr (Or.inl ⟨he,hc⟩))⟩
    exact ⟨z,le_rfl,((four_iff z).mpr (Or.inl ⟨he,hc⟩)).le.trans he.ge⟩

private theorem wt_adjoin (x : Box) (p : E17) : wt (x ⊔ atomBox p) ≤ wt x + 1 := by
  classical
  cases p with
  | inl U =>
    have hd := Submodule.finrank_sup_add_finrank_inf_eq x.1 U.val
    rw [U.property] at hd
    change Module.finrank F ↥(x.1 ⊔ U.val) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  | inr a =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {a}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    have hs : x.2 ∪ {a} = insert a x.2 := by ext; simp [or_comm]
    rw [sup_bot_eq, hs]
    by_cases ha : a ∈ x.2
    · rw [Set.insert_eq_of_mem ha]; omega
    · simp [Set.ncard_insert_of_notMem ha] <;> omega

private theorem R_step (S : Set E17) (p : E17) : R (insert p S) ≤ R S + 1 := by
  let x := close S
  by_cases hs : rk x < 4
  · have he : wt x.val = rk x := (rank_low hs x).mp rfl
    have hw := wt_adjoin x.val p
    obtain ⟨z,hz,hr⟩ := small_upper (x.val ⊔ atomBox p) (by omega)
    have hxz : x.val ≤ z.val := le_sup_left.trans hz
    have hpz : p ∈ points z.val := le_sup_right.trans hz
    have hle : close (insert p S) ≤ z :=
      close_le.mpr (Set.insert_subset hpz ((contained S).trans (points_le.mpr hxz)))
    exact (rank_strict.monotone hle).trans (hr.trans (hw.trans_eq (congrArg (· + 1) he)))
  · have h := rank_strict.monotone (le_top : close (insert p S) ≤ ⊤)
    rw [rank_top] at h
    change rk (close (insert p S)) ≤ rk x + 1
    omega

private theorem insert_rank_eq {S : Set E17} {p : E17} :
    R (insert p S) = R S ↔ p ∈ points (close S).val := by
  have hl := close_mono (Set.subset_insert p S)
  constructor
  · intro he
    have h : close S = close (insert p S) :=
      hl.eq_of_not_lt (fun hh => (rank_strict hh).ne he.symm)
    rw [h]
    exact contained _ (Set.mem_insert p S)
  · intro hp
    exact congrArg rk (le_antisymm (close_le.mpr (Set.insert_subset hp (contained _))) hl)

private theorem R_grow {S : Set E17} {p : E17} (hp : p ∉ points (close S).val) :
    R (insert p S) = R S + 1 := by
  have hn : R (insert p S) ≠ R S := fun h => hp (insert_rank_eq.mp h)
  have := R_mono (Set.subset_insert p S)
  have := R_step S p
  omega

private def Independent (S : Set E17) : Prop := R S = S.ncard

private theorem rank_gap {S T : Set E17} (h : S ⊆ T) :
    R T + S.ncard ≤ R S + T.ncard := by
  classical
  have aux (t : Finset E17) :
      R (S ∪ (t : Set E17)) + S.ncard ≤ R S + (S ∪ (t : Set E17)).ncard := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert p t _ ih =>
      let U := S ∪ (t : Set E17)
      have he : S ∪ (↑(insert p t) : Set E17) = insert p U := by
        ext a
        simp [U, or_assoc, or_left_comm, or_comm]
      rw [he]
      by_cases hp : p ∈ U
      · rw [Set.insert_eq_of_mem hp]; exact ih
      · have hc : (insert p U).ncard = U.ncard + 1 := by
          simp [Set.ncard_insert_of_notMem hp]
        change R U + S.ncard ≤ R S + U.ncard at ih
        have := R_step U p
        omega
  have he : S ∪ T = T := Set.union_eq_right.mpr h
  simpa [he] using aux T.toFinset

private theorem rank_le_card (S : Set E17) : R S ≤ S.ncard := by
  simpa [R_empty] using rank_gap (Set.empty_subset S)

private theorem free_empty : Independent ∅ := by simp [Independent, R_empty]

private theorem hereditary {I J : Set E17} (hJ : Independent J) (h : I ⊆ J) :
    Independent I := by
  have := rank_gap h
  have := rank_le_card I
  unfold Independent at *
  omega

private theorem add_free {I : Set E17} {a : E17} (hI : Independent I)
    (ha : a ∉ points (close I).val) : Independent (insert a I) := by
  have hn : a ∉ I := fun h => ha (contained _ h)
  simp [Independent, R_grow ha, Set.ncard_insert_of_notMem hn, (show R I = I.ncard from hI)]

private theorem outside {I J : Set E17} (h : ¬ close J ≤ close I) :
    ∃ a ∈ J, a ∉ points (close I).val := by
  classical
  by_contra! hn
  exact h (close_le.mpr hn)

private theorem extend_free {I S : Set E17} (hi : Independent I) (hIS : I ⊆ S) :
    ∃ J, I ⊆ J ∧ J ⊆ S ∧ Independent J ∧ close J = close S := by
  classical
  by_cases h : close S ≤ close I
  · exact ⟨I,(fun _ hx => hx),hIS,hi,le_antisymm (close_mono hIS) h⟩
  obtain ⟨a,ha,hn⟩ := outside h
  have hg := R_grow hn
  have hlt : R I < R S := rank_strict (lt_of_le_not_ge (close_mono hIS) h)
  obtain ⟨J,hJ,hJS,hf,he⟩ := extend_free (add_free hi hn) (Set.insert_subset ha hIS)
  exact ⟨J,(Set.subset_insert a I).trans hJ,hJS,hf,he⟩
termination_by R S - R I
decreasing_by omega

private theorem free_max {I S : Set E17} (hi : Independent I) (his : I ⊆ S)
    (he : close I = close S) : Maximal (fun J => Independent J ∧ J ⊆ S) I := by
  refine ⟨⟨hi,his⟩, ?_⟩
  intro J hj hij
  have hle := R_mono hj.2
  have he' : R I = R S := congrArg rk he
  have hc : J.ncard ≤ I.ncard := by
    rw [← (show R J = _ from hj.1), ← (show R I = _ from hi)]
    omega
  by_contra hn
  have := Set.ncard_lt_ncard (lt_of_le_not_ge hij hn) (Set.toFinite J)
  omega

private theorem free_max_extension {I S : Set E17} (hi : Independent I) (his : I ⊆ S) :
    ∃ J, I ⊆ J ∧ Maximal (fun J => Independent J ∧ J ⊆ S) J := by
  obtain ⟨J,hIJ,hJS,hJ,he⟩ := extend_free hi his
  exact ⟨J,hIJ,free_max hJ hJS he⟩

private theorem free_max_top {I : Set E17} (hi : Independent I) :
    Maximal Independent I ↔ close I = ⊤ := by
  constructor
  · intro h
    obtain ⟨J,hIJ,_,hJ,he⟩ := extend_free hi (Set.subset_univ I)
    have e : I = J := le_antisymm hIJ (h.2 hJ hIJ)
    rw [e,he,close_univ]
  · intro he
    have h := free_max hi (Set.subset_univ I) (he.trans close_univ.symm)
    simpa using h

private theorem augment {I J : Set E17} (hi : Independent I)
    (hn : ¬ Maximal Independent I) (hj : Maximal Independent J) :
    ∃ a ∈ J \ I, Independent (insert a I) := by
  have hJ := (free_max_top hj.1).mp hj
  have hI : close I ≠ ⊤ := fun h => hn ((free_max_top hi).mpr h)
  have h : ¬ close J ≤ close I := by rw [hJ]; exact fun h => hI (top_unique h)
  obtain ⟨a,ha,hout⟩ := outside h
  exact ⟨a,⟨ha,fun h => hout (contained _ h)⟩,add_free hi hout⟩

private theorem maximalProperty {α : Type*} [Finite α] (P : Set α → Prop) (X : Set α)
    (extend : ∀ I : Set α, P I → I ⊆ X →
      ∃ J, I ⊆ J ∧ Maximal (fun J => P J ∧ J ⊆ X) J) :
    Matroid.ExistsMaximalSubsetProperty P X := by
  classical
  first
  | solve
    | unfold Matroid.ExistsMaximalSubsetProperty
      intro I
      intros
      obtain ⟨J, hIJ, hm⟩ := extend I (by assumption) (by assumption)
      first
      | exact ⟨J, hIJ, hm⟩
      | exact ⟨J, hm, hIJ⟩
      | simpa only [and_comm] using
          (show ∃ J, I ⊆ J ∧ Maximal (fun J => P J ∧ J ⊆ X) J from ⟨J,hIJ,hm⟩)
      | refine ⟨J, ?_⟩
        have hJ := hm.1.1
        have hX := hm.1.2
        have hmax (Y : Set α) (hY : P Y) (hYX : Y ⊆ X) (hJY : J ⊆ Y) :
            Y ⊆ J := hm.2 ⟨hY,hYX⟩ hJY
        have heq (Y : Set α) (hY : P Y) (hYX : Y ⊆ X) (hJY : J ⊆ Y) :
            J = Y := le_antisymm hJY (hmax Y hY hYX hJY)
        first | solve | aesop | grind [Maximal]
  | have hX := Set.toFinite X
    exact?

private def fullSystem {α : Type*} [Finite α] (P : Set α → Prop) (h0 : P ∅)
    (down : ∀ {I J}, P J → I ⊆ J → P I)
    (aug : ∀ {I B}, P I → ¬ Maximal P I → Maximal P B →
      ∃ e ∈ B \ I, P (insert e I))
    (extend : ∀ {I X}, P I → I ⊆ X →
      ∃ J, I ⊆ J ∧ Maximal (fun J => P J ∧ J ⊆ X) J) :
    IndepMatroid α := by
  classical
  constructor
  case E => exact Set.univ
  case Indep => exact P
  all_goals
    intros
    first
    | exact h0
    | solve | apply down <;> assumption
    | solve | apply aug <;> assumption
    | exact maximalProperty P _ (fun _ hi hs => extend hi hs)
    | exact Set.subset_univ _
    | trivial

private def indepSystem : IndepMatroid E17 :=
  fullSystem Independent free_empty (@hereditary) (@augment) (@free_max_extension)

def exampleMatroid : Matroid E17 := indepSystem.matroid

private theorem ground_eq : exampleMatroid.E = Set.univ := rfl

private theorem matroid_indep (S : Set E17) : exampleMatroid.Indep S ↔ Independent S :=
  Iff.rfl

private theorem asBasis {I S : Set E17} (hi : Independent I) (his : I ⊆ S)
    (he : close I = close S) : exampleMatroid.IsBasis I S := by
  have hm : Maximal (fun J => exampleMatroid.Indep J ∧ J ⊆ S) I := by
    simpa only [matroid_indep] using free_max hi his he
  exact ⟨hm, ground_eq.symm ▸ Set.subset_univ S⟩

theorem matroid_rank (S : Set E17) : exampleMatroid.eRk S = (R S : ℕ∞) := by
  obtain ⟨I,_,his,hi,he⟩ := extend_free free_empty (Set.empty_subset S)
  have hr : I.encard = exampleMatroid.eRk S := (asBasis hi his he).encard_eq_eRk
  have hc : (I.ncard : ℕ∞) = I.encard := (Set.toFinite I).cast_ncard_eq
  rw [← hr, ← hc, ← (show R I = I.ncard from hi), R, he] <;> rfl

private theorem closure_points (S : Set E17) :
    exampleMatroid.closure S = points (close S).val := by
  have subcl (T : Set E17) : T ⊆ exampleMatroid.closure T := by
    have hT : T ⊆ exampleMatroid.E := ground_eq.symm ▸ Set.subset_univ T
    exact (Matroid.subset_closure_iff_forall_subset_isFlat T hT).mpr fun _ _ h => h
  have hr : exampleMatroid.eRk (exampleMatroid.closure S) = exampleMatroid.eRk S := by simp
  have hR : R (exampleMatroid.closure S) = R S := by
    have hcast : (R (exampleMatroid.closure S) : ℕ∞) = (R S : ℕ∞) :=
      (matroid_rank _).symm.trans (hr.trans (matroid_rank _))
    exact_mod_cast hcast
  have he : close S = close (exampleMatroid.closure S) :=
    (close_mono (subcl S)).eq_of_not_lt (fun h => (rank_strict h).ne hR.symm)
  apply Set.Subset.antisymm
  · rw [he]
    exact contained _
  · let T := points (close S).val
    obtain ⟨I,_,his,hi,h⟩ := extend_free free_empty (Set.empty_subset S)
    have hit : I ⊆ T := his.trans (contained S)
    have bS := asBasis hi his h
    have bT := asBasis hi hit (h.trans (close_points (close S)).symm)
    exact (subcl T).trans (bT.closure_eq_closure.symm.trans bS.closure_eq_closure).le

abbrev FlatsOf {α : Type*} (M : Matroid α) := {S : Set α // M.IsFlat S}

private theorem flat_iff_points (S : Set E17) :
    exampleMatroid.IsFlat S ↔ points (close S).val = S := by
  rw [← closure_points]
  exact Matroid.isFlat_iff_closure_eq

def flatsIso : Flat ≃o FlatsOf exampleMatroid where
  toFun x := ⟨points x.val, (flat_iff_points _).mpr (by rw [close_points])⟩
  invFun S := close S.val
  left_inv := close_points
  right_inv S := Subtype.ext ((flat_iff_points _).mp S.property)
  map_rel_iff' := by intro x y; exact points_le

theorem flatsIso_rank (x : Flat) :
    exampleMatroid.eRk (flatsIso x).val = (rk x : ℕ∞) := by
  change exampleMatroid.eRk (points x.val) = _
  rw [matroid_rank, R, close_points]

/-- Evaluate the stage-2 polynomial in flat-lattice coordinates, reading
the rank of each coordinate from its image in the matroid. -/
def flatsDualChow (M : Matroid E17) (e : Flat ≃o FlatsOf M) : Pol :=
  dualChow (fun x => (M.eRk (e x).val).toNat)

theorem matroid_rank_five : exampleMatroid.eRank = 5 := by
  rw [← exampleMatroid.eRk_ground, ground_eq, matroid_rank, R, close_univ, rank_top] <;> rfl

end CFH17

open CFH17 in
theorem caiolo_ferroni_hoster_conjecture_false :
    ∃ M : Matroid (Ground (ZMod 17) (GaloisField 17 4)),
      M.E = Set.univ ∧ M.eRank = 5 ∧
      ∃ e : Flat ≃o FlatsOf M,
        (∀ x, M.eRk (e x).val = (rk x : ℕ∞)) ∧
        ∃ g : Gamma, flatsDualChow M e = g.expand ∧ g.disc < 0 := by
  refine ⟨exampleMatroid, ground_eq, matroid_rank_five, flatsIso, flatsIso_rank,
    gamma actual, ?_, lattice_certificate.2⟩
  have h : (fun x : Flat => (exampleMatroid.eRk (flatsIso x).val).toNat) = rk := by
    funext x
    simp [flatsIso_rank]
  rw [flatsDualChow, h]
  exact lattice_certificate.1

end

#print axioms CFH17.rank_strict
#print axioms CFH17.low_flag_count
#print axioms CFH17.hyperplane_flag_count
#print axioms CFH17.rankFive
#print axioms CFH17.lattice_certificate
#print axioms CFH17.matroid_rank
#print axioms CFH17.flatsIso_rank
#print axioms CFH17.matroid_rank_five
#print axioms caiolo_ferroni_hoster_conjecture_false
```

At \(q=17\), the constructed matroid has rank five, and the dual Chow polynomial of its lattice of flats has negative gamma discriminant.
