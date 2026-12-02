REPORT:
**No nonexempt counterexample.** All 6,120 tested crossings had the predicted consecutive endpoints. For all 5,666 cuts with \(u>0\), both displayed and minimum rotational distance were one. For all 454 cuts with \(u=0\), both distances were \(q\), and the predecessor was the exempt power \(A^q\).

I tested every \(3\le d\le\lfloor n/2\rfloor\) for \(6\le n\le160\), plus \(d\in\{3,7,\lfloor n/3\rfloor,\lfloor n/2\rfloor\}\) at \(n=255,256,257,511,512,513,1023,1024,1025\). For each endpoint pair of ranks \(a,b\), I checked all rotations for minimality. To certify **consecutiveness**, a finite automaton excluded cyclic words having a rotation below \(a+1\); an exact closed-walk computation found none remaining with displayed rank below \(b\). Direct BRGC enumeration independently confirmed every cut through \(n=24\).

| Case | Consecutive first-occurrence words | Exact rank result, \(T=2^d\) |
|---|---|---|
| \(u>0\) | \(AB^{q-1}H \to B^qH\) | \(L=R=2^{u+1}(T^{q-1}-1)/(T-1)+1\) |
| \(u=0\) | \(A^q\to B^q\) | \(a=\lfloor 2T^q/(T+1)\rfloor,\quad b=2(T^q-1)/(T-1)\) |

A small reproducible miss is \(n=6,d=3\): `001001` at rank 14 precedes `011011` at rank 18. Left rotation by three sends the words at ranks \(15,16,17\) to ranks \(1,2,13\), respectively. The endpoint weights are two and four, and the displayed distance is two, so no rotation gives an edge. The predecessor is `(001)` squared: this is an exception, not a counterexample.

**The block argument also explains why this search route is exhausted.** A first occurrence starts at a longest cyclic zero run and ends in one. On the right, with zero runs bounded by \(d-2\), greedily minimizing prefix parity subject to ending in one gives \(B^qH\). On the left, a word beating the proposed endpoint must begin with \(A\), after which suffix rank order reverses. For \(u>0\), beating \(AB^{q-1}H\) therefore requires the prefix \(AB^jA\) for some \(j<q-1\): the first improvement on a \(B\) must extend its zeros by one, and improving on \(H\) would require ending in zero. By rotation minimality, the suffix after **every** \(A\) must be no larger in fresh rank order than the suffix after the initial \(A\). Thus each \(A\) is followed by \(B^kA\) with \(k\le j\): an earlier improvement on a \(B\) forces \(A\), and after \(j\) copies no admissible \(d\)-bit block is smaller than \(A\). Consecutive \(A\)-starts are consequently multiples of \(d\) apart around the circle, contradicting \(u>0\). The proposed left endpoint itself is minimal in its necklace by its unique longest zero run.

For \(u=0\), matching or beating \(A^q\) forces an initial \(AA\); the same rotation comparison then forces every \(A\) to be followed by \(A\). Hence the only misses in this entire class follow powers of the primitive weight-one word \(A\). This supports the conjecture without settling other cuts.
