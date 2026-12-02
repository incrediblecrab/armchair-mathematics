REPORT:

**No counterexample exists among lifts of \(f(x)=x^{(p+1)/2}\) for \(p=7,11,13\).** With \(s=(p+3)/2\) base slopes and \(u\) unsplit slopes, a lift determines at least \(u+2(s-u)=p+3-u\) directions. Thus any counterexample must have at least three unsplit slopes, and the triple search covers every possible hit.

| \(p\) | Triples tested | Triples of kernel dimension \(3,4,5\) | Distinct nonplanar lift classes | Direction count: number of classes |
|---:|---:|---:|---:|---|
| 7 | 10 | 9, 1, 0 | 1 | 11: 1 |
| 11 | 35 | 25, 10, 0 | 1 | 17: 1 |
| 13 | 56 | 36, 18, 2 | 27 | 20: 1; 26: 6; 32: 16; 38: 4 |

For each triple, I row-reduced the equal-divided-difference constraints over \(\mathbb F_p\). I removed \(\operatorname{span}\{1,x,f\}\) by pinning the heights at three noncollinear base points to zero, normalized by nonzero scaling, and deduplicated across triples. For every remaining height I counted the distinct pairs \((\Delta f/\Delta x,\Delta h/\Delta x)\), which represent the spatial directions uniquely because \(\Delta x\ne0\).

The smallest count **among the enumerated lifts** was \((3p+1)/2\) at each prime. An explicit height attaining it is \(h(0)=1\), \(h(x)=0\) otherwise. Its \((p-1)/2\) cross slopes stay unsplit, but each base slope \(+1\) and \(-1\) yields \((p+1)/2\) spatial directions: height slope zero within the nonzero arm, and the distinct slopes \(-1/x\) from the origin’s lift to that arm. Preserving even *all* cross slopes therefore falls short. The lift hypothesis is ruled out at these three primes; the computation does not decide the general conjecture.
