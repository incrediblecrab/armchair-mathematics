REPORT:

**Zero blowups pass the spectral filter \(S<2\lambda_2+1\).** This rules out all \(60{,}800\) multiplicity assignments on the proposed 32 cores, before identifying isomorphic graphs. The certificate works for every 3-connected eight-vertex core, so no ranking of cores or individual root isolation is needed.

Write \(L=\lambda_1\) and \(t=\lambda_2\). The core has at least 12 edges, and each of the \(n-8\) added twins has at least three edges to original vertices. Thus \(m\ge 3n-12\), and the all-ones Rayleigh quotient gives \(L\ge 6-24/n\).

For \(t>0\), the rank bound leaves at most six nonzero eigenvalues after \(L,t\). Their sum is \(-L-t\) and their squared sum is \(S\). Cauchy–Schwarz and completion of the square give the exact certificate
\[
S-(2t+1)\ \ge\ \frac{(L+t)^2}{6}-2t-1
=\frac{(L+t-6)^2}{6}+2L-7
\ \ge\ 5-\frac{48}{n}.
\]
This lower bound increases from \(7/11\) at \(n=11\) to \(13/5\) at \(n=20\). For \(t=0\), Hong’s bound gives \(S=2m-L^2\ge n-1>1\). A negative \(t\) is impossible because the added twins give a zero eigenvalue.

At order \(n\), each core has \(8+\binom82(n-9)\) assignments with one or two enlarged classes, giving \(1{,}900\) per core over the requested range. All satisfy
\[
2m-2L(t+1)=(L-t-1)^2+S-(2t+1)>0.
\]
Since \(LR\ge m\), every one has **\(R>\lambda_2+1\)**. This counterexample hypothesis is ruled out; the computation does not decide the conjecture for unrestricted graphs.
