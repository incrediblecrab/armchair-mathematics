REPORT:

No counterexample survived at \(p=37\). The strengthened sieve left **639 profiles and 842 cap assignments**. Exact chord enumeration rejected every assignment on a single ray, including all 54 assignments with unused budget. No compatibility assumption between different rays was needed. With the global reductions in the research log, this excludes \(p=37\); it does not settle the conjecture for larger primes.

**Tight-ray classification.** I tested all 1,793 normalized \((p,m,b)\) cases with \(2\le b\le m\), \(2(m+b)\le p\), and prime \(7\le p\le73\). Enumerating every possible extra point \((t,h)\) gave none for \(b<m\), and exactly \((1/2,(m-1)/2)\) for \(b=m\). The signed-step argument also explains why: for \(b<m\), it forces \(u=-1\), but then the least absolute representative of \(v=-1/2\) exceeds the interval width. For \(b=m\), both steps have absolute value at most two, so \((u-1)(v+1)=-1\) holds over the integers and forces \((u,v)=(2,-2)\). The progression spans the interval, fixing the height.

For \(b=1\), put \(c=m^{-1}\sum_{a\in A}a\). The axis chords force \(h+tA=A\), hence \(h=(1-t)c\). The chord to \((1,0)\) then has slope \(-c\), so an extra singleton requires \(c\in A\). In that case the allowed \(t\)'s are exactly the nonzero multipliers preserving \(A-c\); all mutual chords also have slope \(-c\). Including the marked point, the capacity is therefore at most \(\gcd(p-1,m-1)\). Direct chord enumeration confirmed this for every \(A\) normalized to contain \(0,1\), for \(2\le m\le5\) at both primes.

| Prime | Raw unordered profiles | Passing profiles | Cap assignments | After tight-ray test | After exact chords |
|---|---:|---:|---:|---:|---:|
| 31, original control | 13,403,194 | 334 | 395 | 18 | 0 |
| 37, charged before assigning caps | 262,971,117 | 639 | 842 | 842 | 0 |

The exact rejections below are disjoint **in the order shown**. Each row specifies an impossible subconfiguration, so it also rejects a ray with larger fibers at the same or a smaller cap.

| Axis size | Required off-axis fiber sizes | Non-axis cap | Rejected at 31 | Rejected at 37 |
|---:|---|---:|---:|---:|
| 3 | 3,3 | 6 | 9 | 583 |
| 3 | 3,3,2,2 | 7 | 3 | 35 |
| 3 | 3,3,3,3 | 8 | 5 | 132 |
| 3 | 3,3,3 | 7 | 1 | 75 |
| 3 | 3,3,3,2 | 8 | — | 6 |
| 3 | 3,3,3,3 | 9 | — | 7 |
| 3 | 3,3,2,2,2 | 8 | — | 1 |
| 4 | 4,4,4 | 9 | — | 3 |

For each row I enumerated axis height sets up to affine equivalence and marked height sets at \(t=1\) up to shear. At every further fiber I tested distinct positions and height subsets, counting the union of **all** slopes \((h-h')/(t-t')\) between different fibers. For example, at \(p=37\) with four off-axis triples and cap 9, the successive placement counts were \(1470,205,3,0\). The extra-direction charge is supported; none of the surviving numerical budgets produced a 37-point candidate.
