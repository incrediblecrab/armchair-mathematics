REPORT:

No counterexample exists in the marked-vector family. Deleting the mark gives \(N_{kq}=0\) at length \(T-1\), where \(T=(k+r)q-r\). Appending any mark gives \(N_{kq}\ge 1\) at length \(T\), and appending \(v=0\) gives exactly one indexed witness: all \(kq\) zeros.

The exact certificate is obtained from the \(kq-1\) unmarked zeros and \(q-1\) copies of each \(e_i\). Without the mark, a zero sum must use zero copies of each \(e_i\), leaving too few terms. With the mark \(v\), coordinate \(i\) forces exactly \(a_i=[-v_i]_q\) copies of \(e_i\). Writing \(A=\sum_i a_i\), the witness must omit exactly \(A\) unmarked zeros. Since \(A\le r(q-1)\le kq-1\), the indexed count is
\[
N_{kq}=\binom{kq-1}{A}\prod_{i=1}^r\binom{q-1}{a_i}>0.
\]

Exact indexed-subset computation matched this formula for all **11,719 marks** across the eight tested parameter triples. At \((q,r,k)=(3,4,4)\), all 81 marks worked: the minimum was \(1\), attained only at \(v=0\), and the maximum was \(5{,}280=\binom{11}{4}2^4\), attained at \(v=(2,2,2,2)\). For fixed \(k,r,a_i\), the count grows as \(k^Aq^{2A}/(A!\prod_i a_i!)\). Thus the family attains the smallest positive indexed count but cannot attain zero at the threshold. The general conjecture remains unresolved.
