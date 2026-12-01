REPORT:
**No counterexample.** For every \(7\le n\le13\), every prescribed-antichain extension of \(M(K_n)\) in H2 has exactly \(n-2\) distinct negative dual Chow zeros. This rules out the entire family in the tested range, not just the full levels. The evidence supports Conjecture 7.3 but does not settle it.

I computed \(\Gamma_{\rm free}\) and every single-split correction \(\Delta_s\) by partition flag counts and Theorem 4.9. Exact rational root isolation gave common separators for all 7 free and 63 full-level polynomials. The table lists positive magnitudes \(c_i\): every polynomial \(P\) at that \(n\) satisfies \((-1)^iP(-c_i)>0\), indexing from \(c_0=0\). The last column is the minimum ratio to the corresponding free value, including the constant and leading coefficients.

| \(n\) | Common separator magnitudes \(c_1,c_2,\ldots\) | Minimum ratio |
|---:|:---|---:|
| 7 | \(1/2\) | \(12741/15061\) |
| 8 | \(1/5,\ 2\) | \(183/217\) |
| 9 | \(1/8,\ 1/2\) | \(2133683/2434788\) |
| 10 | \(1/13,\ 1/3,\ 3\) | \(5444/6219\) |
| 11 | \(1/19,\ 1/4,\ 1\) | \(15059681/16792640\) |
| 12 | \(1/29,\ 1/6,\ 1/2,\ 3\) | \(53852/60071\) |
| 13 | \(1/42,\ 1/9,\ 1/3,\ 2\) | \(5063661410/5555238881\) |

The flag correction is local: if the last flat below coatom rank refines the split into \(i,k\) blocks and \(p\) indicates whether it contains the new element, the change in coatom completions is \(p-{i\brace2}-{k\brace2}\). At \(n=7\), for example, the ascending coefficient vectors are \(\Gamma_{\rm free}=(1764,32908,45183)\) and
\[
\Delta_0=(-120,-2554,-3837),\quad
\Delta_1=(-24,-670,-1194),\quad
\Delta_2=(-12,-366,-696),
\]
with the rest given by reflection. Every computed \(\Delta_s\) was strictly negative coefficientwise. Its constant term was \(-s!(n-2-s)!\), so every full level at fixed \(n\) removed exactly \((n-2)!\) from the free constant term.

**Why mixing levels cannot help:** writing \(D=n-2\), the antichain inequality makes each \(\Gamma\) a convex combination of the tested polynomials, with full-level weights \(h_s/\binom Ds\) and the remaining weight on \(\Gamma_{\rm free}\). All separator signs and the positive leading coefficient therefore persist. They force \(\lfloor D/2\rfloor\) distinct negative \(\Gamma\)-zeros. Each lifts to two distinct negative reciprocal \(H^*\)-zeros, with one additional simple zero at \(-1\) exactly when \(D\) is odd.
