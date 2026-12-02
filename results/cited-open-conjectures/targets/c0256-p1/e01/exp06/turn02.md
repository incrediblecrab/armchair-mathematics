REPORT:

**The exact maximum in the eight-row affine-interval family is \(5M=5N/8\) for every power of two \(M\).** The computation allows arbitrary odd slopes, shifts, and widths independently in each row, so it rules out both proposed slope choices. It does not settle the unrestricted conjecture.

Suppose \(|A|\ge 5M+1\), with \(M\ge2\). Let \(w\) be the width of row \(0\) and \(W\) the largest other width. Proposition 2 bounds the number of odd elements by \(\lfloor8M/3\rfloor\). Summing the constraints from \(B_3(x,x,x)\) over \(x\equiv2\pmod4\) bounds the combined widths of rows \(2,4,6\) by \(2M\). Hence \(3w\ge M+3\) and \(w+7W\ge5M+1\).

The decisive test was \(B_3(8t,8t,z)\). Let \(D\) count the steps \(t\) for which \(8t,16t\in A\). In row-zero slope coordinates, doubling its interval hits \(\min(w,M/2)\) distinct even residues, and the interval contains at least \(\lfloor w/2\rfloor\) even residues. Thus
\[
D\ge \min(w,M/2)+\lfloor w/2\rfloor-M/2>0.
\]
In a row of width \(W\) and slope \(s\), each such step must forbid every translate of \(\{0,p,2p\}\), where \(p=st\bmod M\). Writing \(h=\min(p,M-p)\), this is exactly \(W\le\min(2h,M-h)\). The \(D\) steps give distinct \(p\), so \(3W\le2M-1\) and \(D\le2M-3W+2\).

Exact elimination of these inequalities gave **no feasible parameters for \(w\le M/2\)** and **\(5\le M\le11\) for \(w>M/2\)**. The only remaining power of two, \(M=8\), forces \(W=5\) and \(w\ge6\). That requires \(D\ge3\), but only \(p=3,5\) are safe.

The bound is attained: fill rows \(1,3,4,5,7\) and leave the others empty. Exactly **0 of 120** unordered generator triples with repetition modulo \(8\) have all seven sums in those rows. Reduction modulo \(8\) therefore certifies this \(5M\)-element construction for every \(M\), including \(M=1\), where exhaustive enumeration also gave maximum \(5\).
