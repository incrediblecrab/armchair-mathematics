REPORT:
**No nonexempt span-four pair exists at \(n=39,40,47,53,59\).** The exact SAT search exhausted all 446 cases covering both eligible rank residues and every possible carry depth in \(a\to a+4\), with no restriction on the shared prefix. An independent scan of all 316 exempt predecessors at \(n=39\) found no span-four pair; all 26,287 at \(n=40\) yielded exactly one: **\(2{,}097{,}150\to2{,}097{,}154\)**.

The \(n=40\) hit and the unfiltered controls \(14\to18\), \(30\to34\), and \(62\to66\) have the same exact certificate. Take \(d=20,3,4,5\), respectively, \(n=2d\), and \(C=2^{d+1}\). The endpoint words and their minimum rotation ranks are
\[
(0^{d-1}1)^2 \quad[C-2],\qquad (0^{d-2}11)^2 \quad[C+2].
\]
Left rotation by \(d\) sends the words at interior ranks \(C-1,C,C+1\) to ranks \(1,2,C-3\), respectively. Thus the endpoints are consecutive. Their displayed and minimum rotational Hamming distances are both two, but the predecessor has least period \(d\) and root weight one, so it is exempt.

The span-four hypothesis is ruled out at all five requested lengths. This supports the conjecture without settling other spans or lengths.
