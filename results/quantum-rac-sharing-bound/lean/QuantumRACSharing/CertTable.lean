import QuantumRACSharing.CertSound

/-!
# The vector inequality for even 10 ≤ n ≤ 98 (layer L3)

For each even `n` in `[10, 98]`: a rational `c ≥ (β + √n)/(2β²)` (the least multiple of `1/1000`
with that property), the `2 (n − ⌊β²⌋)` endpoint checks of `certOK`, and `n ≤ 2β²`, each size
decided by the kernel in its own `decide +kernel`.
-/

namespace QuantumRAC

theorem ellipsoidBound_of_cert {n : ℕ} (hn : 0 < n) {c : ℚ}
    (h : (certOK n c && decide ((n : ℚ) ≤ 2 * betaQ n ^ 2)) = true) : EllipsoidBound n := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hb : (n : ℝ) ≤ 2 * beta n ^ 2 := by
    rw [← betaQ_cast hn]
    exact_mod_cast h.2
  exact ellipsoidBound_of_smoothCert hn hb (smoothCert_of_certOK hn h.1)

theorem cert_10 :
    (certOK 10 (93 / 200) && decide (((10 : ℕ) : ℚ) ≤ 2 * betaQ 10 ^ 2)) = true := by
  decide +kernel

theorem cert_12 :
    (certOK 12 (211 / 500) && decide (((12 : ℕ) : ℚ) ≤ 2 * betaQ 12 ^ 2)) = true := by
  decide +kernel

theorem cert_14 :
    (certOK 14 (389 / 1000) && decide (((14 : ℕ) : ℚ) ≤ 2 * betaQ 14 ^ 2)) = true := by
  decide +kernel

theorem cert_16 :
    (certOK 16 (181 / 500) && decide (((16 : ℕ) : ℚ) ≤ 2 * betaQ 16 ^ 2)) = true := by
  decide +kernel

theorem cert_18 :
    (certOK 18 (341 / 1000) && decide (((18 : ℕ) : ℚ) ≤ 2 * betaQ 18 ^ 2)) = true := by
  decide +kernel

theorem cert_20 :
    (certOK 20 (161 / 500) && decide (((20 : ℕ) : ℚ) ≤ 2 * betaQ 20 ^ 2)) = true := by
  decide +kernel

theorem cert_22 :
    (certOK 22 (307 / 1000) && decide (((22 : ℕ) : ℚ) ≤ 2 * betaQ 22 ^ 2)) = true := by
  decide +kernel

theorem cert_24 :
    (certOK 24 (293 / 1000) && decide (((24 : ℕ) : ℚ) ≤ 2 * betaQ 24 ^ 2)) = true := by
  decide +kernel

theorem cert_26 :
    (certOK 26 (141 / 500) && decide (((26 : ℕ) : ℚ) ≤ 2 * betaQ 26 ^ 2)) = true := by
  decide +kernel

theorem cert_28 :
    (certOK 28 (271 / 1000) && decide (((28 : ℕ) : ℚ) ≤ 2 * betaQ 28 ^ 2)) = true := by
  decide +kernel

theorem cert_30 :
    (certOK 30 (131 / 500) && decide (((30 : ℕ) : ℚ) ≤ 2 * betaQ 30 ^ 2)) = true := by
  decide +kernel

theorem cert_32 :
    (certOK 32 (253 / 1000) && decide (((32 : ℕ) : ℚ) ≤ 2 * betaQ 32 ^ 2)) = true := by
  decide +kernel

theorem cert_34 :
    (certOK 34 (49 / 200) && decide (((34 : ℕ) : ℚ) ≤ 2 * betaQ 34 ^ 2)) = true := by
  decide +kernel

theorem cert_36 :
    (certOK 36 (119 / 500) && decide (((36 : ℕ) : ℚ) ≤ 2 * betaQ 36 ^ 2)) = true := by
  decide +kernel

theorem cert_38 :
    (certOK 38 (29 / 125) && decide (((38 : ℕ) : ℚ) ≤ 2 * betaQ 38 ^ 2)) = true := by
  decide +kernel

theorem cert_40 :
    (certOK 40 (113 / 500) && decide (((40 : ℕ) : ℚ) ≤ 2 * betaQ 40 ^ 2)) = true := by
  decide +kernel

theorem cert_42 :
    (certOK 42 (11 / 50) && decide (((42 : ℕ) : ℚ) ≤ 2 * betaQ 42 ^ 2)) = true := by
  decide +kernel

theorem cert_44 :
    (certOK 44 (43 / 200) && decide (((44 : ℕ) : ℚ) ≤ 2 * betaQ 44 ^ 2)) = true := by
  decide +kernel

theorem cert_46 :
    (certOK 46 (21 / 100) && decide (((46 : ℕ) : ℚ) ≤ 2 * betaQ 46 ^ 2)) = true := by
  decide +kernel

theorem cert_48 :
    (certOK 48 (103 / 500) && decide (((48 : ℕ) : ℚ) ≤ 2 * betaQ 48 ^ 2)) = true := by
  decide +kernel

theorem cert_50 :
    (certOK 50 (101 / 500) && decide (((50 : ℕ) : ℚ) ≤ 2 * betaQ 50 ^ 2)) = true := by
  decide +kernel

theorem cert_52 :
    (certOK 52 (99 / 500) && decide (((52 : ℕ) : ℚ) ≤ 2 * betaQ 52 ^ 2)) = true := by
  decide +kernel

theorem cert_54 :
    (certOK 54 (97 / 500) && decide (((54 : ℕ) : ℚ) ≤ 2 * betaQ 54 ^ 2)) = true := by
  decide +kernel

theorem cert_56 :
    (certOK 56 (191 / 1000) && decide (((56 : ℕ) : ℚ) ≤ 2 * betaQ 56 ^ 2)) = true := by
  decide +kernel

theorem cert_58 :
    (certOK 58 (187 / 1000) && decide (((58 : ℕ) : ℚ) ≤ 2 * betaQ 58 ^ 2)) = true := by
  decide +kernel

theorem cert_60 :
    (certOK 60 (23 / 125) && decide (((60 : ℕ) : ℚ) ≤ 2 * betaQ 60 ^ 2)) = true := by
  decide +kernel

theorem cert_62 :
    (certOK 62 (181 / 1000) && decide (((62 : ℕ) : ℚ) ≤ 2 * betaQ 62 ^ 2)) = true := by
  decide +kernel

theorem cert_64 :
    (certOK 64 (89 / 500) && decide (((64 : ℕ) : ℚ) ≤ 2 * betaQ 64 ^ 2)) = true := by
  decide +kernel

theorem cert_66 :
    (certOK 66 (7 / 40) && decide (((66 : ℕ) : ℚ) ≤ 2 * betaQ 66 ^ 2)) = true := by
  decide +kernel

theorem cert_68 :
    (certOK 68 (173 / 1000) && decide (((68 : ℕ) : ℚ) ≤ 2 * betaQ 68 ^ 2)) = true := by
  decide +kernel

theorem cert_70 :
    (certOK 70 (17 / 100) && decide (((70 : ℕ) : ℚ) ≤ 2 * betaQ 70 ^ 2)) = true := by
  decide +kernel

theorem cert_72 :
    (certOK 72 (21 / 125) && decide (((72 : ℕ) : ℚ) ≤ 2 * betaQ 72 ^ 2)) = true := by
  decide +kernel

theorem cert_74 :
    (certOK 74 (83 / 500) && decide (((74 : ℕ) : ℚ) ≤ 2 * betaQ 74 ^ 2)) = true := by
  decide +kernel

theorem cert_76 :
    (certOK 76 (163 / 1000) && decide (((76 : ℕ) : ℚ) ≤ 2 * betaQ 76 ^ 2)) = true := by
  decide +kernel

theorem cert_78 :
    (certOK 78 (161 / 1000) && decide (((78 : ℕ) : ℚ) ≤ 2 * betaQ 78 ^ 2)) = true := by
  decide +kernel

theorem cert_80 :
    (certOK 80 (159 / 1000) && decide (((80 : ℕ) : ℚ) ≤ 2 * betaQ 80 ^ 2)) = true := by
  decide +kernel

theorem cert_82 :
    (certOK 82 (157 / 1000) && decide (((82 : ℕ) : ℚ) ≤ 2 * betaQ 82 ^ 2)) = true := by
  decide +kernel

theorem cert_84 :
    (certOK 84 (31 / 200) && decide (((84 : ℕ) : ℚ) ≤ 2 * betaQ 84 ^ 2)) = true := by
  decide +kernel

theorem cert_86 :
    (certOK 86 (153 / 1000) && decide (((86 : ℕ) : ℚ) ≤ 2 * betaQ 86 ^ 2)) = true := by
  decide +kernel

theorem cert_88 :
    (certOK 88 (19 / 125) && decide (((88 : ℕ) : ℚ) ≤ 2 * betaQ 88 ^ 2)) = true := by
  decide +kernel

theorem cert_90 :
    (certOK 90 (3 / 20) && decide (((90 : ℕ) : ℚ) ≤ 2 * betaQ 90 ^ 2)) = true := by
  decide +kernel

theorem cert_92 :
    (certOK 92 (37 / 250) && decide (((92 : ℕ) : ℚ) ≤ 2 * betaQ 92 ^ 2)) = true := by
  decide +kernel

theorem cert_94 :
    (certOK 94 (147 / 1000) && decide (((94 : ℕ) : ℚ) ≤ 2 * betaQ 94 ^ 2)) = true := by
  decide +kernel

theorem cert_96 :
    (certOK 96 (29 / 200) && decide (((96 : ℕ) : ℚ) ≤ 2 * betaQ 96 ^ 2)) = true := by
  decide +kernel

theorem cert_98 :
    (certOK 98 (18 / 125) && decide (((98 : ℕ) : ℚ) ≤ 2 * betaQ 98 ^ 2)) = true := by
  decide +kernel

theorem ellipsoidBound_mid {n : ℕ} (h10 : 10 ≤ n) (h98 : n ≤ 98) (he : Even n) :
    EllipsoidBound n := by
  interval_cases n
  · exact ellipsoidBound_of_cert (by norm_num) cert_10
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_12
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_14
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_16
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_18
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_20
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_22
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_24
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_26
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_28
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_30
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_32
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_34
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_36
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_38
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_40
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_42
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_44
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_46
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_48
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_50
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_52
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_54
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_56
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_58
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_60
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_62
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_64
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_66
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_68
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_70
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_72
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_74
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_76
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_78
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_80
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_82
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_84
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_86
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_88
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_90
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_92
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_94
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_96
  · exact absurd he (by decide)
  · exact ellipsoidBound_of_cert (by norm_num) cert_98

end QuantumRAC
