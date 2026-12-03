REPORT:

**The greedy bound works for every \(q=2^a\), \(a\ge1\).** On \(\mathbb F_{q^8}\), join distinct vertices when their difference is not a \((q+1)\)-st power. The recurrence certifies \(\omega\ge 2q+2\), enough to prove (3) strictly for this entire family. No polynomial absence test is needed.

Exact adjacency spectra from the Walsh transform give these checks. Here \(u_i\) is the number of common neighbors after \(i\) greedy clique choices.

| \(q\) | Eigenvalue (multiplicity) | Exact \(s^+\) | Greedy certificate |
|---:|---|---:|---|
| 2 | \(170\ (1),\ 10\ (85),\ -6\ (170)\) | \(37{,}400\) | \(u_5\ge24\), so \(\omega\ge6\) |
| 4 | \(52{,}428\ (1),\ 204\ (13{,}107),\ -52\ (52{,}428)\) | \(3{,}294{,}156{,}096\) | \(u_9\ge8{,}650\), so \(\omega\ge10\) |

For the uniform certificate, put \(n=q^8\), \(h=q/(q+1)\), and \(c=q^4+q\). The degree is \(k=h(n-1)\) and the least eigenvalue is \(b=-c/(q+1)\). The latter holds uniformly: over \(\mathbb F_{q^2}\), each nontrivial multiplicative character of order dividing \(q+1\) has canonical Gauss sum \(q\), by summing over \(\mathbb F_q\)-lines. Its degree-four norm lift has Gauss sum \(-q^4\) by Davenport–Hasse. Expanding the nonpower indicator in these characters gives the two nonprincipal eigenvalues \(q(q^4-1)/(q+1)\) and \(b\).

In a nonempty common-neighbor set of size \(u_i\), the least-eigenvalue bound gives average internal degree at least \(b+(k-b)u_i/n\). Choosing a vertex of at least that degree and using \((k-b)/n=h+1/[q^4(q+1)]\) gives
\[
u_{i+1}+c\ge h(u_i+c),\qquad u_0=n.
\]
Thus \(u_i\ge(n+c)h^i-c\). This lower bound stays positive through \(i=2q+1\): \((1+1/q)^q<3\) gives \(h^{2q+1}>2/27\), while \(2q^8\ge32q^4>27(q^4+q)\) for \(q\ge2\). One more vertex therefore extends the clique to size \(2q+2\).

Finally, \(s^+\le\operatorname{tr}(A^2)=nk\), so
\[
\frac{s^+}{n^2}\le\frac{k}{n}<h
=\left(1-\frac1{2q+2}\right)^2-\frac1{4(q+1)^2}
<\left(1-\frac1\omega\right)^2.
\]
This excludes the family as a source of counterexamples; it does not settle (3) for arbitrary graphs.
