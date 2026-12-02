REPORT:

**The deletion-and-marker hypothesis is ruled out for every \(q=3^a\ge9\).** Every sequence in this family has \(N_{5q}>0\), regardless of which eight signed terms are deleted or which nine markers are added. This excludes the proposed counterexamples; it does not settle the conjecture for arbitrary sequences.

The first exact computation gives an odd-length zero sum to work with. Here \(D(G)=1+5(q-1)+2(3-1)=5q\). Sum Lemma 2.1 over all ways to omit \(uq\) indices from the \(10q-1\) terms, for \(u=0,\ldots,4\). By Lucas’ theorem the coefficient of \(N_{jq}\) is \((-1)^j\binom{9-j}{u}\bmod 3\). Combining the five rows with weights \((2,1,0,1,2)\) gives
\[
N_q+2N_{3q}+2N_{7q}+N_{9q}\equiv1\pmod3.
\]
Thus some odd-length zero sum exists. **Keep its indexed marker subset \(J\) fixed.** It suffices to realize the same axis residues using exactly \(L=5q-|J|\) signed terms.

For a feasible lift \(d_i\in[-B_i,A_i]\), the attainable lengths on axis \(i\) run in steps of two from \(|d_i|\) to \(A_i+B_i-|A_i-B_i-d_i|\). Put \(h_i=(n_i-1)/2\) and \(\delta_i=|A_i-B_i|\). Each required residue has a lift satisfying
\[
c_i(d_i):=\max\bigl(|d_i|,\ |A_i-B_i-d_i|\bigr)\le h_i+\delta_i.
\]
Indeed, if both counts are at least \(h_i\), use the centered lift. Otherwise both quantities in the maximum are at most \(\max(A_i,B_i)\le h_i+\delta_i\).

If these lifts give the wrong total parity, the original odd zero sum guarantees that at least one axis admits the other lift. Switching that axis flips parity because \(n_i\) is odd. On the switched axis \(c_i\le n_i-1=2h_i\), so the parity-correct lifts satisfy
\[
\sum_i c_i\le\sum_i h_i+8+\max_i h_i=3q+7.
\]
The exact enumeration of all **385 deletion orbits** gave worst computed cost bounds \(33,87,249,735\) for \(q=9,27,81,243\), respectively. The uniform bound covers every larger power as well: there are \(T=10q-10\) surviving signed terms, and
\[
\min(L,T-L)\ge5q-10\ge3q+7\qquad(q\ge9).
\]
Consequently \(L\) lies inside the summed attainable interval and has the correct parity. Adding opposite pairs reaches \(L\) exactly; adjoining \(J\) gives the required \(5q\)-term zero sum.
