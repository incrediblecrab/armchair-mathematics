import GanTanHuang.General

/-!
# Conjecture 1.7 of Gan, Tan and Huang (arXiv:2611.22824v1) fails for k = 7 and k = 8

The witness is K_{2,t} with pendant leaves: two hubs 0 and 1, middles 2, …, t+1 each joined to
both hubs, and d − 2 leaves on each middle, so n = 2 + t + t(d − 2) = 2 + t(d − 1). The hubs have
degree t ≥ d and the middles degree 2 + (d − 2) = d, so θ₊ = t + 2. A leaf can only end a path,
and the interior of a path lives in K_{2,t}, where it has at most 5 vertices; so every path has at
most 7 vertices, i.e. length at most 6, and there is no P_8 (k = 7) and no P_9 (k = 8).

With m = ⌊(k−3)/4⌋ = 1 and t = d the threshold of Conjecture 1.7 is exactly d + 2 = θ₊:
* k = 7: t = d = 7, n = 44, threshold 9 = θ₊;
* k = 8: t = d = 8, n = 58, threshold 10 = θ₊.
The conjecture's hypothesis is `θ₊ ≥ threshold`, so equality is enough.
-/

open SimpleGraph Finset

namespace GanTanHuang17

/-- The middle vertex that leaf `j` hangs from. -/
def leafMid (t j : ℕ) : ℕ := 2 + (j - (t + 2)) % t

theorem leafMid_lt (t j : ℕ) (ht : 0 < t) : leafMid t j < t + 2 := by
  unfold leafMid
  have := Nat.mod_lt (j - (t + 2)) ht
  omega

theorem two_le_leafMid (t j : ℕ) : 2 ≤ leafMid t j := by
  unfold leafMid
  omega

/-- K_{2,t} with pendant leaves on `Fin n`: hubs `0, 1`; middles `2, …, t+1`, each joined to both
hubs; every `j ≥ t + 2` is a leaf joined only to the middle `leafMid t j`. -/
def KL (t n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ((i : ℕ) < 2 ∧ 2 ≤ (j : ℕ) ∧ (j : ℕ) < t + 2)
    ∨ ((j : ℕ) < 2 ∧ 2 ≤ (i : ℕ) ∧ (i : ℕ) < t + 2)
    ∨ (t + 2 ≤ (j : ℕ) ∧ (i : ℕ) = leafMid t j ∧ (i : ℕ) < t + 2)
    ∨ (t + 2 ≤ (i : ℕ) ∧ (j : ℕ) = leafMid t i ∧ (j : ℕ) < t + 2)
  symm := ⟨fun _ _ h => by
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨fun _ h => by rcases h with h | h | h | h <;> omega⟩

instance (t n : ℕ) : DecidableRel (KL t n).Adj := fun i j =>
  inferInstanceAs (Decidable (((i : ℕ) < 2 ∧ 2 ≤ (j : ℕ) ∧ (j : ℕ) < t + 2)
    ∨ ((j : ℕ) < 2 ∧ 2 ≤ (i : ℕ) ∧ (i : ℕ) < t + 2)
    ∨ (t + 2 ≤ (j : ℕ) ∧ (i : ℕ) = leafMid t j ∧ (i : ℕ) < t + 2)
    ∨ (t + 2 ≤ (i : ℕ) ∧ (j : ℕ) = leafMid t i ∧ (j : ℕ) < t + 2)))

theorem KL_adj (t n : ℕ) (i j : Fin n) :
    (KL t n).Adj i j ↔ (((i : ℕ) < 2 ∧ 2 ≤ (j : ℕ) ∧ (j : ℕ) < t + 2)
      ∨ ((j : ℕ) < 2 ∧ 2 ≤ (i : ℕ) ∧ (i : ℕ) < t + 2)
      ∨ (t + 2 ≤ (j : ℕ) ∧ (i : ℕ) = leafMid t j ∧ (i : ℕ) < t + 2)
      ∨ (t + 2 ≤ (i : ℕ) ∧ (j : ℕ) = leafMid t i ∧ (j : ℕ) < t + 2)) := Iff.rfl

theorem KL_connected (t n : ℕ) (ht : 0 < t) (hn : t + 2 ≤ n) : (KL t n).Connected := by
  rw [connected_iff_exists_forall_reachable]
  have h0 : (0 : ℕ) < n := by omega
  refine ⟨⟨0, h0⟩, fun w => ?_⟩
  have mid : ∀ m : Fin n, 2 ≤ (m : ℕ) → (m : ℕ) < t + 2 → (KL t n).Reachable ⟨0, h0⟩ m :=
    fun m h1 h2 => Adj.reachable (Or.inl ⟨show (0 : ℕ) < 2 by norm_num, h1, h2⟩)
  have h2 : (2 : ℕ) < n := by omega
  by_cases hw : (w : ℕ) < 2
  · have hadj : (KL t n).Adj ⟨2, h2⟩ w := Or.inr (Or.inl ⟨hw, le_refl 2, by show 2 < t + 2; omega⟩)
    exact (mid ⟨2, h2⟩ (le_refl 2) (by show 2 < t + 2; omega)).trans hadj.reachable
  · by_cases hw' : (w : ℕ) < t + 2
    · exact mid w (by omega) hw'
    · have hl := leafMid_lt t w ht
      have hm : leafMid t w < n := by omega
      have hadj : (KL t n).Adj ⟨leafMid t w, hm⟩ w :=
        Or.inr (Or.inr (Or.inl ⟨by omega, rfl, hl⟩))
      exact (mid ⟨leafMid t w, hm⟩ (two_le_leafMid t w) hl).trans hadj.reachable

/-- A leaf has only one neighbour, so it cannot sit strictly inside a path. -/
theorem KL_interior (t n : ℕ) {a b c : Fin n} (hab : (KL t n).Adj a b) (hbc : (KL t n).Adj b c)
    (hac : a ≠ c) : (b : ℕ) < t + 2 := by
  have hac' : (a : ℕ) ≠ (c : ℕ) := fun h => hac (Fin.ext h)
  rw [KL_adj] at hab hbc
  omega

/-- Between two non-leaves the edges are hub–middle, so hubs and middles alternate. -/
theorem KL_alt (t n : ℕ) {b c : Fin n} (hb : (b : ℕ) < t + 2) (hc : (c : ℕ) < t + 2)
    (hbc : (KL t n).Adj b c) : ((b : ℕ) < 2 ↔ ¬ (c : ℕ) < 2) := by
  rw [KL_adj] at hbc
  omega

/-- Every path in K_{2,t} with pendant leaves has at most 7 vertices, i.e. length at most 6. -/
theorem KL_path_length (t n : ℕ) {u v : Fin n} (p : (KL t n).Walk u v) (hp : p.IsPath) :
    p.length ≤ 6 := by
  by_contra hlen
  have hc := p.isChain_adj_support
  have hn := hp.support_nodup
  have hl : 8 ≤ p.support.length := by rw [Walk.length_support]; omega
  generalize p.support = l at hc hn hl
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _ | ⟨h, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp only [List.length_cons, List.length_nil] at hl
  all_goals try omega
  simp only [List.isChain_cons_cons] at hc
  obtain ⟨hab, hbc, hcd, hde, hef, hfg, hgh, -⟩ := hc
  have hac : a ≠ c := by rintro rfl; simp at hn
  have hbd : b ≠ d := by rintro rfl; simp at hn
  have hce : c ≠ e := by rintro rfl; simp at hn
  have hdf : d ≠ f := by rintro rfl; simp at hn
  have heg : e ≠ g := by rintro rfl; simp at hn
  have hfh : f ≠ h := by rintro rfl; simp at hn
  have hbf : b ≠ f := by rintro rfl; simp at hn
  have hcg : c ≠ g := by rintro rfl; simp at hn
  have ib := KL_interior t n hab hbc hac
  have ic := KL_interior t n hbc hcd hbd
  have i_d := KL_interior t n hcd hde hce
  have ie := KL_interior t n hde hef hdf
  have i_f := KL_interior t n hef hfg heg
  have ig := KL_interior t n hfg hgh hfh
  have a1 := KL_alt t n ib ic hbc
  have a2 := KL_alt t n ic i_d hcd
  have a3 := KL_alt t n i_d ie hde
  have a4 := KL_alt t n ie i_f hef
  have a5 := KL_alt t n i_f ig hfg
  have nbd : (b : ℕ) ≠ (d : ℕ) := fun h => hbd (Fin.ext h)
  have ndf : (d : ℕ) ≠ (f : ℕ) := fun h => hdf (Fin.ext h)
  have nbf : (b : ℕ) ≠ (f : ℕ) := fun h => hbf (Fin.ext h)
  have nce : (c : ℕ) ≠ (e : ℕ) := fun h => hce (Fin.ext h)
  have neg : (e : ℕ) ≠ (g : ℕ) := fun h => heg (Fin.ext h)
  have ncg : (c : ℕ) ≠ (g : ℕ) := fun h => hcg (Fin.ext h)
  omega

/-! ### k = 7: t = d = 7, n = 44 -/

theorem theta_KL7 : thetaPlus (KL 7 44) 7 = 9 := by
  unfold thetaPlus
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide +kernel

theorem bound_KL7 : bound17 44 7 7 = 9 := by
  unfold bound17
  simp only [floor_m 7 1 (by norm_num) (by norm_num)]
  norm_num

theorem not_conjecture17At_7 : ¬ Conjecture17At 7 := by
  intro h
  obtain ⟨u, v, p, hp, hlen⟩ :=
    h 44 7 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (KL 7 44)
      (KL_connected 7 44 (by norm_num) (by norm_num))
      (by rw [theta_KL7, bound_KL7]; norm_num)
  have := KL_path_length 7 44 p hp
  omega

/-! ### k = 8: t = d = 8, n = 58 -/

theorem theta_KL8 : thetaPlus (KL 8 58) 8 = 10 := by
  unfold thetaPlus
  simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide +kernel

theorem bound_KL8 : bound17 58 8 8 = 10 := by
  unfold bound17
  simp only [floor_m 8 1 (by norm_num) (by norm_num)]
  norm_num

theorem not_conjecture17At_8 : ¬ Conjecture17At 8 := by
  intro h
  obtain ⟨u, v, p, hp, hlen⟩ :=
    h 58 8 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (KL 8 58)
      (KL_connected 8 58 (by norm_num) (by norm_num))
      (by rw [theta_KL8, bound_KL8]; norm_num)
  have := KL_path_length 8 58 p hp
  omega

/-! ### Every k ≥ 4 -/

/-- Conjecture 1.7 fails for every k ≥ 4. -/
theorem not_conjecture17At_ge4 (k : ℕ) (hk : 4 ≤ k) : ¬ Conjecture17At k := by
  rcases (show k = 7 ∨ k = 8 ∨ (k ≠ 7 ∧ k ≠ 8) by omega) with rfl | rfl | ⟨h7, h8⟩
  · exact not_conjecture17At_7
  · exact not_conjecture17At_8
  · exact not_conjecture17At_of k hk h7 h8

end GanTanHuang17
