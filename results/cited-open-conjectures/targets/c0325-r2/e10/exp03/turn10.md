REPORT:

No counterexample was found. **The singleton-gluing amplifier cannot produce one from any nice rank-three seed whose smaller private block has size at most five**, at any multiplicity. A viable prime-size seed therefore needs at least \(1+6+6=13\) hyperplanes. The larger seeds tested also favored existence of a simultaneous base, but that search was incomplete.

The size exclusion comes from deconing the singleton \(h\). If no private plane is safe, every red line must contain a finite crossing of at least two blue lines, and conversely. For private sizes \(a\le b\), distinct blue lines must witness distinct red pairs, so \(b\le\binom a2\). The two colors’ witnesses also consume disjoint red–blue incidences, giving \(2(a+b)\le ab\). This rules out \(a<4\). For \(a=4,5\), I enumerated assignments of same-color pairs to parallel classes or opposite-color witnesses:

| \(a\) | \(b\), in order | Completed incidence assignments | Passing Melchior on every subfamily |
|---|---|---|---|
| 4 | 4, 5, 6 | 3, 6, 1 | 0 |
| 5 | 5, 6, 7, 8, 9, 10 | 9, 38, 14, 2, 0, 0 | 0 |

For example, the sole \((4,6)\) completion has \((t_2,t_3,t_4)=(4,9,4)\), whereas Melchior requires at least seven double points. Thus every real seed in the stated size range has a safe **private** pivot. It stays safe after gluing: two forms from another copy cannot span it. Deletion preserves \(h\) and does not increase either block size; restriction replaces the pivot’s copy by a factor of rank at most two, still sharing \(h\). In a rank-two factor every private pivot is safe. Proposition 2.4 therefore gives an inductive factorization recursively for the entire glue, and Jambu–Paris supplies the simultaneous base.

As a direct check of the amplifier, take equal primes \(p=q=5\) and forms
\[
h=x-2y-2z,\qquad
R=(z,y-2z,y-z,x-2y),\qquad
D=(y,x-y-2z,x-y,x-2z).
\]
Of 25 positive-side bases, exactly four had \(U_s=F_4^2\), and all four were lattices by the principal-upper-filter intersection test. One is represented by \((-11,-2,-4)\). Exact factorization gave \(M=195\), hence \(k=197\). Repeating this base works at that multiplicity and every other one.

In the 49-normal primitive height-two box, with both private blocks spanning rank three, all 1,711 tested \((4,4)\) seed/singleton cases and all 133 tested \((6,6)\) cases had a one-sided lattice match. The size-four search finished; the size-six search covered 34,988 of 64,476 candidate red-block representatives. A later attempted extension failed its independent niceness check and contributes no further exclusion. **No seed lacking a one-sided lattice match is established.**
