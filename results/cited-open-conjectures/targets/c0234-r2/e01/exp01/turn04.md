REPORT:

**No counterexample.** The four-consecutive-edge construction certifies \(g(D(9,q))=g(D(10,q))=14\) for every prime power \(q\ge4\) except \(q=5\). At \(q=5\), none of the \(4^4=256\) admissible weight tuples in this family works. That excludes the construction, not a 14-cycle in the graph.

Enumerating the matchings of \(C_7\) gave \(Q_c=z^7\) exactly when \(A+B+C+D=-7,\ AD=14,\ AC+BD=0\). For characteristic other than 2 or 7, the proposed parametrization has exactly \(q-\deg\gcd(J,X^q-X)\) valid parameters. The counts at \(q=5,9,11,13,25\) were respectively \(0,4,6,10,20\). Thus the \(q-11\) lower bound suffices for every \(q>11\), and it is sharp at \(q=11^6\). In characteristic 2, weights \((1,1+x,x,1,1,1,1)\) work for every \(x\ne0,1\); in characteristic 7, all-one weights work.

**Direct certificate from (1).** The specialization \(x=-4\) gives the integer color increments
\[
u=(5,-3,-3,-3,1,-2,5),\qquad v=(-1,2,-5,-5,3,3,3).
\]
Starting at the all-zero edge, successively add \(u_i\) to the left color and \(v_i\) to the right color, reconstructing each vertex by (1). Both final vertices were zero, and all \(14\cdot9=126\) edge-equation residuals were zero over the integers. No increment vanishes modulo any prime \(p\ge7\), so this single word certifies a backtrackless 14-circuit in every such characteristic. Truncating coordinate 10 preserves its color increments and hence backtracklessness at \(k=9\).

For the parameter families, the same closure check was exact over \(\mathbb Q(x)\) and \(\mathbb F_2(x)\): from weights \(c_1,\ldots,c_7\), take \(w_1=1,\ w_{i+1}=1/(c_iw_i)\) for \(i=1,\ldots,6\), and \(h=1/(c_7w_7w_1)\). The interleaved increment word is \(w_1,\ldots,w_7\) followed by \(hw_1,w_2/h,hw_3,w_4/h,hw_5,w_6/h,hw_7\). Equation (1) returned both vertices to zero. At valid parameters all increments remain nonzero, so the paper’s lower bound makes the certified length the exact girth.
