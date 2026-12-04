```lean
namespace EightWeight

def zchar {ι : Type*} (s : Finset ι) (x : Cube ι) : ℤ :=
  ∏ i ∈ s, TileResynthesis.sgn (x i)

def layer {ι : Type*} (G : Finset ι) (p : ℕ) (x : Cube ι) : ℤ :=
  ∑ s ∈ G.powersetCard p, zchar s x

abbrev Profile := ℕ × ℕ × ℕ

def row {ι : Type*} (A B C : Finset ι) (p : Profile) (x : Cube ι) : ℤ :=
  layer A p.1 x * layer B p.2.1 x * layer C p.2.2 x

def cost (p : Profile) := p.1 + 4*p.2.1 + 9*p.2.2

def linear {ι : Type*} [Fintype ι] (w : ι → ℕ) (x : Cube ι) : ℤ :=
  ∑ i, (w i : ℤ) * zchar {i} x

def residual {ι : Type*} [Fintype ι] (w : ι → ℕ) (A B C : Finset ι)
    (Q : Finset (Profile × ℤ)) (m : ℤ) (x : Cube ι) : ℤ :=
  m * linear w x - ∑ q ∈ Q, q.2 * row A B C q.1 x

noncomputable def pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (g : Cube ι → ℤ) : ℝ :=
  average fun x => f x * (g x : ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_sum {β : Type*} (f : Cube ι → ℝ) (U : Finset β)
    (g : β → Cube ι → ℤ) :
    pair f (fun x => ∑ s ∈ U, g s x) = ∑ s ∈ U, pair f (g s) := by
  unfold pair
  simp only [Int.cast_sum, Finset.mul_sum]
  exact cut_avg_sum U _

theorem pair_scale (f : Cube ι → ℝ) (a : ℤ) (g : Cube ι → ℤ) :
    pair f (fun x => a * g x) = (a : ℝ) * pair f g := by
  unfold pair
  simp only [Int.cast_mul, mul_left_comm (f _) (a : ℝ)]
  exact cut_avg_scale _ _

theorem pair_sub (f : Cube ι → ℝ) (g h : Cube ι → ℤ) :
    pair f (fun x => g x - h x) = pair f g - pair f h := by
  simp only [pair, average, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem pair_char (f : Cube ι → ℝ) (s : Finset ι) :
    pair f (zchar s) = fourierCoeff f s := by
  have hz (b : Bool) : (TileResynthesis.sgn b : ℝ) = sign b := by
    cases b <;> norm_num [TileResynthesis.sgn, sign]
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  simp only [pair, zchar, Int.cast_prod, hz, character]

theorem pair_row_zero (w : ι → ℕ) (A B C : Finset ι)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, w i = 1) (hb : ∀ i ∈ B, w i = 2) (hc : ∀ i ∈ C, w i = 3)
    (f : Cube ι → ℝ) (D : ℕ)
    (hcap : ∀ s : Finset ι, D < ∑ i ∈ s, w i ^ 2 → fourierCoeff f s = 0)
    (p : Profile) (hp : D < cost p) : pair f (row A B C p) = 0 := by
  have expand : row A B C p = fun x =>
      ∑ u ∈ C.powersetCard p.2.2, ∑ t ∈ B.powersetCard p.2.1,
        ∑ s ∈ A.powersetCard p.1, zchar s x * zchar t x * zchar u x := by
    funext x
    simp only [row, layer, Finset.sum_mul, Finset.mul_sum]
  rw [expand, pair_sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [pair_sum]
  apply Finset.sum_eq_zero
  intro t ht
  rw [pair_sum]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨hsA, hsc⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨htB, htc⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨huC, huc⟩ := Finset.mem_powersetCard.mp hu
  have hst : Disjoint s t := hab.mono hsA htB
  have hstu : Disjoint (s ∪ t) u :=
    Finset.disjoint_union_left.mpr ⟨hac.mono hsA huC, hbc.mono htB huC⟩
  have zU {v y : Finset ι} (h : Disjoint v y) (x : Cube ι) :
      zchar v x * zchar y x = zchar (v ∪ y) x := by
    simp only [zchar, Finset.prod_union h]
  simp_rw [zU hst, zU hstu]
  rw [pair_char]
  apply hcap
  have hsum (V : Finset ι) (m : ℕ) (hm : ∀ i ∈ V, w i = m) :
      (∑ i ∈ V, w i ^ 2) = V.card * m^2 := by
    calc
      _ = ∑ _i ∈ V, m^2 := Finset.sum_congr rfl fun i hi => by rw [hm i hi]
      _ = _ := by simp
  rw [Finset.sum_union hstu, Finset.sum_union hst,
    hsum s 1 (fun i hi => ha i (hsA hi)), hsum t 2 (fun i hi => hb i (htB hi)),
    hsum u 3 (fun i hi => hc i (huC hi)), hsc, htc, huc]
  simpa [cost, Nat.mul_comm] using hp

theorem certificate (w : ι → ℕ) (A B C : Finset ι)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (ha : ∀ i ∈ A, w i = 1) (hb : ∀ i ∈ B, w i = 2) (hc : ∀ i ∈ C, w i = 3)
    (D : ℕ) (Q : Finset (Profile × ℤ)) (m : ℤ) (hm : 0 < m)
    (hq : ∀ q ∈ Q, D < cost q.1)
    (hnum : (∑ x, |residual w A B C Q m x|)^2 ≤
      ((Fintype.card (Cube ι) : ℤ)*m)^2 * (D : ℤ))
    (f : Cube ι → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcap : ∀ s : Finset ι, D < ∑ i ∈ s, w i ^ 2 → fourierCoeff f s = 0) :
    (∑ i, (w i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt D := by
  let R := residual w A B C Q m
  let N := Fintype.card (Cube ι)
  let G := ∑ x, |R x|
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlin : pair f (linear w) = ∑ i, (w i : ℝ) * fourierCoeff f {i} := by
    unfold linear
    rw [pair_sum]
    simp only [pair_scale, pair_char, Int.cast_natCast]
  have hid : pair f R = (m : ℝ) * ∑ i, (w i : ℝ) * fourierCoeff f {i} := by
    change pair f (fun x => m * linear w x - ∑ q ∈ Q, q.2 * row A B C q.1 x) = _
    rw [pair_sub, pair_scale, hlin, pair_sum]
    have hz : (∑ q ∈ Q, pair f (fun x => q.2 * row A B C q.1 x)) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq'
      rw [pair_scale, pair_row_zero w A B C hab hac hbc ha hb hc f D hcap q.1 (hq q hq'),
        mul_zero]
    rw [hz, sub_zero]
  have hu : pair f R ≤ (N : ℝ)⁻¹ * (G : ℝ) := by
    unfold pair average
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
    simp only [G, Int.cast_sum, Int.cast_abs]
    apply Finset.sum_le_sum
    intro x _
    calc
      f x * (R x : ℝ) ≤ |f x * (R x : ℝ)| := le_abs_self _
      _ ≤ |(R x : ℝ)| := by
        rw [abs_mul]
        simpa using mul_le_mul_of_nonneg_right (hf x) (abs_nonneg (R x : ℝ))
  have hs : (G : ℝ)^2 ≤ ((N : ℝ)*(m : ℝ))^2*(D : ℝ) := by
    change G^2 ≤ ((N : ℤ)*m)^2 * (D : ℤ) at hnum
    exact_mod_cast hnum
  have hg : (G : ℝ) ≤ (N : ℝ)*(m : ℝ)*Real.sqrt D := by
    by_contra! h
    have hh := mul_self_lt_mul_self (show 0 ≤ (N : ℝ)*(m : ℝ)*Real.sqrt D by positivity) h
    have he : ((N : ℝ)*(m : ℝ)*Real.sqrt D)^2 = ((N : ℝ)*(m : ℝ))^2*(D : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [hs, hh, he]
  apply (mul_le_mul_iff_of_pos_left hm').mp
  calc
    _ = pair f R := hid.symm
    _ ≤ _ := hu
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ)*(m : ℝ)*Real.sqrt D) :=
      mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hN.le)
    _ = _ := by field_simp

def wgt8 (a b : ℕ) (i : Fin 8) : ℕ :=
  if i.val < 8 - (a+b) then 3 else if i.val < 8-a then 2 else 1

def grp8 (a b k : ℕ) : Finset (Fin 8) := Finset.univ.filter (fun i => wgt8 a b i = k)

theorem grp_mem (a b k : ℕ) (i : Fin 8) (h : i ∈ grp8 a b k) : wgt8 a b i = k :=
  (Finset.mem_filter.mp h).2

theorem grp_dis (a b k l : ℕ) (h : k ≠ l) : Disjoint (grp8 a b k) (grp8 a b l) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact h ((grp_mem a b k i hi).symm.trans (grp_mem a b l i hj))

def lo8 (r : ℕ) := r % 64
def hi8 (r : ℕ) := (r / 64) % 64
def m8 (r : ℕ) : ℤ := ((r / 4096) % 4096 : ℕ)

def item8 (r t : ℕ) : Profile × ℤ :=
  let v := (r >>> (32 + 24*t)) % 16777216
  let z : ℤ := (v / 1024 : ℕ)
  ((v % 8, (v / 8) % 8, (v / 64) % 8), if (v / 512) % 2 = 1 then -z else z)

def q8 (r : ℕ) : Finset (Profile × ℤ) :=
  (Finset.range ((r >>> 24) % 256)).image (item8 r)

def tab8 : ℕ → ℕ → Finset ℕ
  | 1, 1 => {0x408000c40020010c1, 0xc4001001204, 0x781000701000681000b88000b08000a88000f40000ec008001489, 0x4c90005010021880015080016c005004693, 0xf49000f81000908001540040039db, 0x1fe8}
  | 1, 2 => {0x808000c40020010c1, 0x611000c4002001204, 0x701000681000b50000ad0000a50000b08000a88000f40000ec009001409, 0xb11000691000901000a88000ec005002551, 0x4910004d00013400012c004002696, 0x508000940020019db, 0x1fe8}
  | 1, 3 => {0x808000c40020010c1, 0x611000a18000c4003001204, 0x4d90004590006c9000649000b01000a81000ad0000a50001308001288001ac00b002349, 0x1ed0001e50003f08003a880056c00500840e, 0x891000898001b08001688002ec005004551, 0x6d90004c90009010008d0001108050027d6, 0x71801001be0, 0x1ff0}
  | 1, 4 => {0x808000c40020010c1, 0x621000611000a18000c4004001204, 0x8a10008210004d90004590006c9000649000a810008e0000860000ad0000a50001288001ac00d002349, 0x6810006d0000650000a88000ec00500140e, 0x8590008910008c9000c60002e88004ac006008551, 0xaa10006d90004c9000ae00008d0050027d6, 0x1fe0}
  | 1, 5 => {0x808000c40020010c1, 0x621000611000a28000a18000c4005001204, 0xc690008a1000821000459000649000a810010a8001028000860000a500012880b002349, 0x2269002281000828001650003a880500840e, 0xa69000491000860000498000a8805002551, 0x6a1000aa802001896, 0x1fe3}
  | 1, 6 => {0x808000c40020010c1, 0x631000621000611000a28000a18000c4006001204, 0xc69001021000c59001649001870001028001a18003a500800c2c9, 0x1421001459005470005428002460003a500601040c, 0x66900067000046003002611, 0x1fd9}
  | 2, 1 => {0x808000c40020010c1, 0xc4001001204, 0x7490006c9000649000b01000a81001308001288001b40001ac009002349, 0x110a00088a0011420008c20015490008c9000901000e88000f40001ac00a00354e, 0x70a000742000749000501000d0800154006002916, 0x1fe5}
  | 2, 2 => {0x808000c40020010c1, 0x611000c4002001204, 0x6c9000649000b01000a81000ad0000a50001308001288001ac009002349, 0x452000681000b08000e880016c00500248e, 0x9110008910004c90008d00012c005002693, 0x508010019db, 0x1fe8}
  | 2, 3 => {0x808000c40020010c1, 0x611000a18000c4003001204, 0x4d90004590006c9000649000a81000ad0000a50001288001ac009002349, 0x6810006d0000650000a88000ec00500140e, 0x4d200088a000cc20004910008c90004d0001288001ac008003551, 0x6d90004d002001896, 0x1fe3}
  | 2, 4 => {0x808000c40020010c1, 0x621000611000a18000c4004001204, 0x8a1000821000459000649000a81000860000a5000128808002349, 0x821000459000860000a500012880500240e, 0x88a0006a1000491000c6000128805003551, 0x6a101001896, 0x1fe3}
  | 2, 5 => {0x808000c40020010c1, 0x621000611000a28000a18000c4005001204, 0xc69000821000459000649001028000860000a5007002349, 0x821000c59001028001a500400840e, 0x66900046002001611, 0x1fd9}
  | 3, 1 => {0x603000808000c4003001081, 0x408000c40020010c3, 0x60a00184002002144, 0xc4001001206, 0xac9000a49000f01000e81001b08001a880026c007003349, 0x9030008830004c20013080012880016c00600250e, 0x4c9000901001108030027d5, 0x1fe0}
  | 3, 2 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x60a000a1100184003002144, 0x611000c4002001206, 0x4930004130004cb00044b0006c2000642000681000ad0000a50000a88000ec00b001289, 0x4d2000452000a81000ed0000e50001288001ac00700240b, 0xa930016cb00108a003891002cc90070d00052c0070105d1, 0x8d001001898, 0x1fe3}
  | 3, 3 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x61a00060a000a1100121800184005002144, 0x611000a18000c4003001206, 0x49300041300044b00069a00061a000642000659000681000e98000e18000a50000a880c001289, 0x45b00084b000452000c59001281000e50002288070043cb, 0x859000c91001098000a8804003550, 0x1fd6}
  | 3, 4 => {0x603000808000c4003001081, 0x808000840020010c3, 0x61a00060a000a21000a1100121800184006002144, 0x621000611000a18000c4004001206, 0x42300045b00041300044b000642000a60000a18000a5008001289, 0xa2300045b00084b000452000821000c59001060000e50080043cb, 0x45900086002002550, 0x1fd6}
  | 4, 1 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x60a00184002002144, 0xc4001001206, 0x12c40012440004cb00044b000ec9000e490012810022880032c009004309, 0x681000a88000ec00300148d, 0x4c90006c002001693, 0x1fdb}
  | 4, 2 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x60a000a1100184003002144, 0x611000c4002001206, 0x654000642000649000a81000e5000128806002289, 0xc4b000852001a81001a50003288050063cb, 0x49100068802001550, 0x1fd6}
  | 4, 3 => {0x603000808000c4003001081, 0x808000c40020010c3, 0x61a00060a000a1100121800184005002144, 0x611000a18000c4003001206, 0x81a000452000642000c59000e49001a5006006289, 0x45400045b00084b000452000c59000e50060043cb, 0x65b010025d0, 0x1fd8}
  | 5, 1 => {0x605000603000808000c4004001081, 0x405000808000c40030010c3, 0x60a00184002002144, 0x40c001840020021c6, 0x84001001208, 0x642000a49000a8100128804002289, 0x84d00044b000a81001288040023cb, 0xa8c001c8a020145d0, 0x1fd8}
  | 5, 2 => {0x605000603000808000c4004001081, 0x405000808000c40030010c3, 0x60a000a1100184003002144, 0x40c000a11001840030021c6, 0x611000c4002001208, 0xa1500064d000654000642000649000e5006002289, 0x649000a500200234b, 0x4520100348e, 0x1fd3}
  | 6, 1 => {0x605000603000808000c4004001081, 0x405000808000c40030010c3, 0x60e00060a00184003002144, 0x40c001840020021c6, 0xc4001001208, 0x642000a4902003289, 0x6490100234b, 0x1fce}
  | _, _ => ∅

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem all_num : ∀ a b : Fin 7, ∀ r ∈ tab8 a b,
    0 < m8 r ∧ (∀ q ∈ q8 r, hi8 r < cost q.1) ∧
    (∑ x, |residual (wgt8 a b) (grp8 a b 1) (grp8 a b 2) (grp8 a b 3)
      (q8 r) (m8 r) x|)^2 ≤
      ((Fintype.card (Cube (Fin 8)) : ℤ)*m8 r)^2 * (lo8 r : ℤ) := by
  decide

theorem all_cover : ∀ a b : Fin 7, 0 < a.val → 0 < b.val → a.val+b.val < 8 →
    ∀ t : Fin 64, 0 < t.val → ∃ r ∈ tab8 a b,
      lo8 r ≤ t.val ∧ t.val ≤ hi8 r ∧ (t.val = 63 → q8 r = ∅) := by
  decide

theorem all_profiles (a b : Fin 7) (ha : 0 < a.val) (hb : 0 < b.val)
    (hab : a.val+b.val < 8) (D : ℕ) (f : Cube (Fin 8) → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (hcap : ∀ s : Finset (Fin 8), D < ∑ i ∈ s, wgt8 a b i ^ 2 → fourierCoeff f s = 0) :
    (∑ i, (wgt8 a b i : ℝ) * fourierCoeff f {i}) ≤ Real.sqrt D := by
  by_cases h0 : D = 0
  · subst D
    have hw : ∀ a b : Fin 7, ∀ i : Fin 8, 0 < wgt8 a b i ^ 2 := by decide
    have hz (i : Fin 8) : fourierCoeff f {i} = 0 := hcap {i} (by simpa using hw a b i)
    simp [hz]
  let t : Fin 64 := ⟨min D 63, by omega⟩
  have ht0 : 0 < t.val := by change 0 < min D 63; omega
  obtain ⟨r, hr, hlo, hhi, hend⟩ := all_cover a b ha hb hab t ht0
  obtain ⟨hm, hq, hn⟩ := all_num a b r hr
  have hld : lo8 r ≤ D := hlo.trans (min_le_left D 63)
  apply certificate (wgt8 a b) (grp8 a b 1) (grp8 a b 2) (grp8 a b 3)
    (grp_dis a b 1 2 (by decide)) (grp_dis a b 1 3 (by decide))
    (grp_dis a b 2 3 (by decide)) (grp_mem a b 1) (grp_mem a b 2) (grp_mem a b 3)
    D (q8 r) (m8 r) hm ?_ ?_ f hf hcap
  · intro q h
    by_cases hD : D ≤ 63
    · have he : t.val = D := min_eq_left hD
      exact lt_of_le_of_lt (he ▸ hhi) (hq q h)
    · have he : t.val = 63 := min_eq_right (by omega)
      simp [hend he] at h
  · exact hn.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hld) (sq_nonneg _))

end EightWeight
```
