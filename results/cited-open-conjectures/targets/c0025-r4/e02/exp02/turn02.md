REPORT:

**None of the four nonsingular-line actions is a counterexample.** The smallest derangement proportion is \(1022501/2274480\), for \(\Omega_7(3)\) on the 351 lines of norm \(1\). Both proportions in dimension 9 lie between the two in dimension 7. This rules out the stated hypothesis, not a counterexample elsewhere.

For \(Q(x)=\sum_i x_i^2\) over \(\mathbb F_3\), let \(a\) be the value of \(Q\) on either nonzero vector of a line, and let \(D\) count derangements on the norm-\(a\) orbit.

| \(d\) | \(a\) | Degree | \(D\) | \(\delta=D/\lvert G\rvert\) | \(325D-89\lvert G\rvert\) |
|---:|---:|---:|---:|---:|---:|
| 7 | 1 | 351 | 2,061,362,016 | \(1022501/2274480\) | +261,846,355,680 |
| 7 | 2 | 378 | 2,102,098,752 | \(280729/612360\) | +275,085,794,880 |
| 9 | 1 | 3321 | 29,692,299,772,730,880 | \(15910225787/35249891040\) | +3,795,154,083,887,961,600 |
| 9 | 2 | 3240 | 29,690,353,307,714,832 | \(5028853880033/11142404582400\) | +3,794,521,482,757,746,000 |

**Class certificate.** A line is fixed exactly when its nonzero vectors lie in \(\ker(g-I)\) or \(\ker(g+I)\). A retained class therefore contributes its entire size to \(D\) exactly when neither eigenspace represents \(a\). The 52 retained \(SO_7(3)\)-classes sum to \(\lvert\Omega_7(3)\rvert=4,585,351,680\); the 194 retained \(SO_9(3)\)-classes sum to \(\lvert\Omega_9(3)\rvert=65,784,756,654,489,600\). For each of the four actions, the class-size-weighted sum of fixed-line counts equals the group order, confirming transitivity by orbit counting.

The omitted classes, using the computation’s 1-based lexicographic IDs for retained \(SO\)-classes and inclusive ranges, are:

| \((d,a)\) | Omitted class IDs |
|---|---|
| \((7,1)\) | 16–18, 20, 24, 42–43, 45–46, 48, 50, 52 |
| \((7,2)\) | 1–4, 13, 15, 42–43, 45–47, 50, 52 |
| \((9,1)\) | 61–70, 74–76, 91–93, 95–96, 162–165, 167, 171–173, 175, 183–186, 188, 190–191, 194 |
| \((9,2)\) | 1–21, 44–52, 55–58, 60, 162–166, 171–174, 183–187, 190–191, 194 |
