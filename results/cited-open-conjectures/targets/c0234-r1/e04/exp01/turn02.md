REPORT:

**\(g(D(18,8))=22\).** The proposed factorization obstruction is false: the search found 7,194 normalized matrices that peel to the identity, and every recovered word replayed as a 22-cycle under equation (1). Thus \((18,8)\) is not a counterexample to Conjecture 1.

**Explicit certificate.** Use \(\mathbb F_8=\mathbb F_2[z]/(z^3+z+1)\), encoding each element by the bits of its coefficients, so \(2=z\) and \(4=z^2\). Starting at the all-zero edge, apply these color increments in order, changing the left color first and alternating sides:
```
1 7 5 7 2 3 6 7 1 6 6 3 4 4 4 6 1 1 4 3 2 1
```
At each step hold the opposite vertex fixed and solve (1) in increasing coordinate order, setting \(l_1=l_2\) immediately after computing \(l_2\) on a left update. Replay returned to the all-zero edge. The 22 updated vertices were distinct, and all \(22\cdot17=374\) cyclic adjacency residuals were zero, including on the closing edge. This gives the upper bound 22; the paper’s lower bound \(g_{18}=22\) gives equality.

**Factor search.** The 28,672 normalized \((A,D)\) pairs yielded 19,556 monic quintic divisors \(B\), counted across pairs. Of these, 7,194 peeled completely; the other 12,362 first failed at reverse steps 2 through 8, with respective counts \(2468,2196,1902,1728,1488,1290,1290\). Every nonzero \(A\) admitted complete factorizations. The displayed word came from \(A=1\) and the following coefficient tuples, in increasing degree:
\[
D=(3,1,1,0,1),\qquad B=(4,4,5,6,4,1),\qquad C=(7,1,5,5,5,1).
\]
