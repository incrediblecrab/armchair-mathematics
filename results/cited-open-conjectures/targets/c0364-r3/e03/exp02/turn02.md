REPORT:

No counterexample occurs anywhere in this Pieri family. For every integer \(t\ge1\), the base coefficient of \(B+tH\) is three **if and only if** \(q_2=g_3=0\). In every such case, the stretched coefficient is exactly \(2M+1\) for all \(M\ge1\). The seed \(t=0\) has the same formula.

I enumerated all 512 supports. For their binary representatives, the pairs (base count at \(t=1\), stabilized base count) were \((3,3)\) on 128 supports, \((5,6)\) on 256, and \((11,20)\) on 128. Exact primal and dual LP certificates gave stabilization thresholds of zero on the 128 survivors and two on the other 384 supports.

**Certificate for arbitrary parameter sizes.** Let \(b_i,c_i\) count twos and threes in row \(i\), and write \(x=(b_2,b_3,b_4,b_5,c_3,c_4,c_5)\). Ones are determined by row lengths. When \(q_2=g_3=0\), row 2 is empty, so \(b_2=0\) and the lattice word forces \(c_3=0\). All \(2M\) twos must occur before the threes in row 5 are read, so \(b_5=0\). The lattice word through the threes in row 4 gives \(c_4\le b_3\). Column strictness gives the reverse bound: row 4 has at most \(Mtq_4\) ones, hence \(b_4+c_4\ge2M=b_3+b_4\). Thus the only possibilities are
\[
x=(0,s,2M-s,0,0,s,2M-s),\qquad 0\le s\le2M.
\]
Every integer \(s\) is feasible: these are precisely the stretched seed tableaux with \(Mtq_i\) ones added in row \(i\).

For the excluded supports, a fourth base tableau already exists at \(t=1\): \(x=(1,0,1,0,0,1,1)\) for \(q_2=1\) alone, and \(x=(0,1,1,0,0,0,2)\) for \(g_3=1\) alone. At fixed \(x\), every LR inequality slack is nondecreasing in each \(tq_i,tg_i\), so these witnesses persist for all larger parameters. The proposed mechanism therefore never enlarges the seed segment while retaining base count three; this rules out the hypothesis, not the general conjecture.
