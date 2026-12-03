REPORT:

**No counterexample occurs in this family, for any integer \(t\ge1\).** At the specified middle row degree, the classical and formal harmonic nullities are both **3**. The obstruction to a rank jump is that all three isolated maps land in the same \((3t+1)\)-dimensional space, and the classical sum already fills it.

Exact rational elimination for \(t=1,\ldots,6\) gave
\[
\dim H=3t+4,\qquad
(\operatorname{rank}Y_1,\operatorname{rank}Y_2,\operatorname{rank}Y_3)
=(3t+1,2t+1,t+1),\qquad R=3t+1.
\]
The following certificate explains the pattern for all \(t\). Its row identities were also checked exactly at \(t=8,12,16,24,32\), including all 109,926 order-\(m\) rows at \(t=32\).

Write \(F_{ij}(s,v)\) for the divided-power source coefficient with \(k=e_i+e_j\) and second-row exponents \((b-s-v,s,v)\), on its feasible indices. Since \(r_1=0\), write \(F_{22}=B_v,\ F_{33}=C_s,\ F_{23}=E_s\); the index of \(E\) ranges from \(0\) to \(3t+1\). The classical order-\(m\) equations with remaining chunk in column 2 or 3 give, respectively,
\[
F_{12}(s,v)=-B_v-E_s,\qquad F_{13}(s,v)=-C_s-E_{b-v}.
\]
With the remaining chunk in column 1, differentiation of second-row order \(h\) therefore gives
\[
F_{11}(s,v)=B_v+C_s+E_{s+h}+E_{b-v-h}.
\]
For every \(0\le s\le t,\ 0\le v\le2t\), both \(h=2t-v\) and \(h=2t-v+1\) are feasible: the corresponding residual first-column exponents are \(c-s\) and \(c-s-1\), where \(c=b-2t\in[t+1,2t]\). Subtracting these rows gives
\[
E_p-E_{p-1}=E_c-E_{c-1},\qquad p=s+2t-v+1.
\]
These \(p\) cover every integer from \(1\) to \(3t+1\). Thus \(E_s=I+Ls\). Conversely, with this choice the displayed equations hold for every feasible \(h\), leaving \(B_v,C_s,I,L\) free. This gives \(\dim H=3t+4\).

On \(H\), the three order-\(2m\) outputs on the full \((s,v)\) rectangle are exactly
\[
Y_1=B_v+C_s+2I+L(b+s-v),\qquad Y_2=B_v,\qquad Y_3=C_s.
\]
Every output is of the form \(f(s)+g(v)\), a space of dimension \(3t+1\). Both \(Y_1\) and \(Y_1+Y_2+Y_3\) surject onto it by taking \(I=L=0\) and varying \(B,C\). Hence the **entire** cleared pencil has rank at most \(R=3t+1\), and its value at \(z=0\), namely \(Y_1/2\), certifies formal rank at least \(R\). This rules out a jump identically, not just at the three isolating evaluations. The maximal-spacing hypothesis is therefore ruled out as a source of counterexamples; the general conjecture remains open here.
