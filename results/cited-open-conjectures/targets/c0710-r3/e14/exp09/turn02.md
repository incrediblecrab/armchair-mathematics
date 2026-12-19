REPORT:

No counterexample in the prescribed multiplier box. All **22,926** selected curve–multiplier pairs have **exactly four squares** in every 100-term window containing their seed. The benchmark \(Q(100;24,1)=16\), so a counterexample needs 17.

| Curve | Odd \(2049<k\le65535\) forcing ≥14 primes | Most primes forced | Exact square indices across all seed-containing windows |
|---|---:|---:|---|
| \(E_1\) | 11,907 | 40 at \(k=36959\) | \(\{0,1,2,4\}\) |
| \(E_2\) | 11,019 | 34 at \(k=65519\) | \(\{0,1,12,24\}\) |

**Exact exclusion:** For each selected \(k\), I tested every index in \([-95,99]\) on \(E_1\) or \([-75,99]\) on \(E_2\), the respective unions of the eligible windows. At each good prime \(5\le p\le211\) where \(kG\) had finite, defined slope, I removed \(n\) if \(1+n\lambda(kG)\) was a quadratic nonresidue. This rules out an integer square \(B+nA\): \(B\) is a square and is nonzero modulo every prime used for that multiplier. Every non-seed index was removed; the four seed indices are actual squares by odd-multiple squareclass preservation.

Forcing many prime factors worked, but did not produce even a fifth hit. This rules out the tested box, not larger multipliers, windows omitting the seed, or other progressions.
