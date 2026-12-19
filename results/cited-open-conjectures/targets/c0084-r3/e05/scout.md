I don’t know a published counterexample to the **literal maximal-neighbor** statement. The \(B_3\) control degrees can be recovered exactly, and the affine \(A_5\) search has an independent three-row test. Neither result decides the conjecture.

1. **Glued \(B_3\): use the amalgam normal form and the coatom complement.** With \(H=\langle a,b\rangle\), the Coxeter presentation gives \(F_c *_H F_d\): there is no \(c,d\) relator. The classical normal form for amalgamated products (Serre, *Trees*) can therefore check equality of mixed subwords. For an exact control inside \(F_i\), write \(w_0=w_0(F_i)=-I\). Order reversal by right multiplication by \(w_0\) gives
   \[
   y\not\le i w_0\quad\Longleftrightarrow\quad i\not\le y w_0
   \quad\Longleftrightarrow\quad y\in H w_0.
   \]
   At \(ab\), the excluded reflection labels are thus the reflections in \(H w_0\): only \(ab w_0\), since \(a,b\) reflect in perpendicular planes. At \(iab\), the excluded labels are the reflections in \(H w_0 i\): its only determinant-\(-1\) candidates are \(w_0ai,w_0bi\), neither an involution since \(ai,bi\) have orders \(3,4\) in some order. Of the nine reflections, respectively eight and nine remain. The top has length eight, so the defects are **zero and one**. Here \(iab\) itself retains both descents: the control is a jump, not a counterexample.

2. **Type \(D\): use a native order check and test the strongest parabolic first.** Proctor’s *Classical Bruhat orders and lexicographic shellability* (1982) is a source for an order check independent of subword enumeration. In the stated window convention, retaining both fork descents means \(u_1>u_2\) and \(u_1+u_2<0\), equivalently \(u_2<-|u_1|\). Apply this to the **literal** signed-swap image. For a fixed zero bottom \(x\), top \(w\), and positive witness, \(C=D_R(x)\cap D_R(w)\) is decisive: a positive image retaining \(C\) detects for every admissible \(J\subseteq C\); if none retains \(C\), then \(C\) itself gives the failure. For degree counts only, the parabolic lifting property permits the shortcut \(tu\le w\iff m_C(tu)\le w\). Count reflection labels, not distinct lifts.

3. **Affine \(A_5\): test the three cuts directly.** Use the affine permutation rank criterion of Björner–Brenti, *Affine permutations of type A* (1996): with \(R_u(i,j)=\#\{k\le i:u(k)\ge j\}\), one has \(u\le w\) iff \(R_u\le R_w\) entrywise. For these tops it suffices to check rows **\(i=0,2,4\)** for all thresholds \(j\). Indeed, at each odd \(i\), the descending pair in \(w\) gives
   \[
   R_w(i,j)=\min\{R_w(i-1,j)+1,\ R_w(i+1,j)\}.
   \]
   Every candidate \(u\) satisfies the corresponding upper bound, so the even rows imply the odd ones; periodicity handles the rest. This identifies exactly which cuts reject each reflection image without constructing any lifted top.

For the final degree certificate, strong exchange (Humphreys, *Reflection Groups and Coxeter Groups*, 1990) justifies reversing **all** single-letter deletions of one reduced word, not just covers. Each \(u\) has exactly \(\ell(u)\) downward reflection neighbors, so \(q_w(u)=\#\mathrm{up}-(\ell(w)-\ell(u))\) is exact even in the proposed corank truncation. What is still missing is a zero bottom with a positive witness and zero defect at **every** literal maximal upward neighbor.
