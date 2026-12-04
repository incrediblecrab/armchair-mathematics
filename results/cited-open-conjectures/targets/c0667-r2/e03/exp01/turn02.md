REPORT:

**No counterexample.** All 1,091 finite joins tested had a larger adjacency gap than the best balanced double comet of the same order. Even the best join lost by a factor greater than **26.129**. The hypothesis succeeds at matching the dressed radii, but that match did not produce a competitive finite-tree gap.

Of 710 nonisomorphic rooted ends of orders 6–10 with root degree at least two, all 710 had a qualifying dressed root. Exactly 232,821 unordered pairs passed the detached-radius separation test; none had identical dressed radii. I tested the 64 pairs with the smallest certified dressed-mismatch upper bounds at every eligible connector length. The resulting orders were 22–39; order 40 is unreachable since \(10+10+20-1=39\). Dressed roots were isolated by Sturm counts after clearing powers of \(q\). Finite gaps were certified by leaf-deletion characteristic polynomials and multiplicity-aware Sturm isolation, including for every legal same-order comet.

**The uniquely closest dressed pair** has these edge lists, with root `0` in each independently labeled tree:
```text
A: (0,1) (0,2) (0,3) (0,4) (4,5) (5,6) (6,7)
B: (0,1) (1,2) (1,3) (0,4) (4,5) (4,6) (4,7) (7,8) (7,9)
```
With \(S=2^{72}\), its exact mismatch certificates are
\[
\begin{aligned}
S\,|\rho_A-\rho_B|&\in[706585967385848445495,\ 706585967385848445497],\\
S\,|z_A-z_B|&\in[11570749462799929,\ 11570749462799931].
\end{aligned}
\]
Thus dressing reduced a detached mismatch of about \(0.1496\) to \(2.45\times10^{-6}\). Every other qualifying pair had scaled dressed mismatch at least \(26212027698132522\). Nevertheless, this pair’s **best** finite gap ratio was \(56.828321\ldots\), at \(L=5\); the ratio increased at every subsequent length, exceeding \(1023\) at \(L=20\).

**The best finite join overall** instead came from the pair ranked 64th by dressed mismatch:
```text
A: (0,1) (0,2) (2,3) (2,4) (2,5) (2,6) (6,7)
B: (0,1) (0,2) (0,3) (3,4) (4,5) (4,6) (4,7) (4,8) (8,9)
```
For both reported pairs, the best join connects the two roots by a five-edge path with four new internal vertices, giving \(n=22\). With \(D=2^{48}\), the exact comparison is:

| Order-22 tree | Certified interval for \(D\,g\) |
|---|---:|
| Closest dressed pair, \(L=5\) | \([10983520222868,\ 10983520222870]\) |
| Best finite pair, \(L=5\) | \([5050095912546,\ 5050095912548]\) |
| Best balanced comet, \(C(5,12)\) | \([193275465348,\ 193275465350]\) |

The smallest ratio anywhere in the sweep was therefore at least \(5050095912546/193275465350>26.129\). This rules out the selected joins, not the untested pairs or the conjecture.
