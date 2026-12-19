REPORT:

No counterexample was found. **For every power of two \(q\ge8\), the maximum length of a sequence on the proposed two-lift support with \(N_{5q}=0\) is exactly \(10q-7\).** Thus the hypothesis misses the required length by exactly one term throughout the dyadic family. The searches at \(q=10,12,14\) were incomplete. This does not settle the conjecture for unrestricted sequences.

The exact search tested quotient counts \(x_v\) summing to \(5q\). With \(t=x_u\), a quotient zero lifts to a zero precisely when
\[
\left[\sum_v\max(0,x_v-A_v),\ \sum_v\min(x_v,B_v)\right]
\]
contains an integer congruent to \(-tq/2\bmod q\). Each successful test produced a multiplicity vector \(w\): any table avoiding that witness must have some capacity below the corresponding entry of \(w\). Branching on those inequalities exhausted the four symmetry-reduced, \(q\)-zero-free root boxes in **313 boxes at \(q=8\)** and **4,988 at \(q=16\)**. A separate **12,343-box** cover handled every dyadic \(q\ge16\) at once. Its witnesses use grids of denominator \(4\) or \(8\); scaling by \(q/4\) or \(q/8\) makes the selected \(u\)-count even, so the half-period offset vanishes.

The \(q\)-zero-free reduction does not discard a possible dyadic counterexample. Two disjoint \(q\)-zeros supply padding of lengths \(0,q,2q\). While the available padding is \(0,\ldots,bq\) in steps of \(q\), with \(2\le b\le4\), Olson’s formula in \(G\oplus C_q\) supplies a \(jq\)-zero from \(6q-6\) remaining terms, \(1\le j\le5\). It either pads to \(5q\) or extends the padding through \((b+j)q\). If there is a \(q\)-zero but no disjoint second one, removing it leaves \(9q-6=D(G\oplus C_{4q})\) terms, giving a \(4q\)- or \(8q\)-zero. The former suffices. Inside the latter, a \(3q\)-zero has a \(5q\)-zero complement; absent a \(3q\)-, \(4q\)-, or \(5q\)-zero, two successive applications of the \(6q-6\) bound must each give a \(2q\)-zero. Their union pads to \(5q\).

**Sharp control:** in column order \(0,e_1,e_2,e_3,e_4,e_5,u\), take
\[
A=(5q-1,q-1,q-1,q-1,q/2-1,q/2-1,0),\qquad B=(q-1,0,0,0,0,0,0).
\]
Every nonzero term is a basis element occurring fewer times than its order, so a zero sum can use only copies of zero. The exact indexed count is therefore \(\binom{5q-1}{5q}=0\) at length \(10q-7\); adding one zero makes it \(\binom{5q}{5q}=1\) at the required length.
