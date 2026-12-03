**The proposed composite-order graph classes in both \(\mathrm{PSL}_3(3)\) and \(\mathrm{PSL}_3(4)\) can be excluded without enumeration.** For the four-point hypothesis, any witness would already give one in a **finite simple latin quandle**. Neither conclusion settles the augmentation conjecture for finite latin quandles; I have no counterexample.

**1. Graph automorphisms: use transpose-congruence.** Gow’s classical theorem says that every invertible matrix over a field is congruent to its transpose. Thus \(A^{\mathsf T}=tAt^{\mathsf T}\) for some \(t\). Taking determinants gives \((\det t)^2=1\); in dimension three, replacing \(t\) by \(-t\) if necessary gives \(\det t=1\) without changing the congruence. Consequently, for \(c=A\tau\),
\[
c^{-1}=A^{\mathsf T}\tau=tct^{-1}.
\]
This descends to projective matrices and gives conjugacy under the specified \(T\), not merely under \(\mathrm{PGL}\). If \(c\) has composite order, then \(c\ne c^{-1}\). The row at \(c\) therefore has the explicit collision \(c*c=c*c^{-1}=c\). No orbit-sum search is needed for either family.

**2. Sporadic classes: use permutation characters as well as power maps.** The pre-paper sources I would use are the *ATLAS of Finite Groups*, the GAP Character Table Library, and ordinary character orthogonality. Write \(H=C_J(c)\), \(C=c^J\), and \(m_\chi=\langle\chi,\operatorname{Ind}_H^J1\rangle\). Your collision count has the nonnegative expression
\[
K=|C|\sum_{\substack{\chi\in\operatorname{Irr}(J)\\\chi\ne1}}
       \frac{m_\chi\,|\chi(c)|^2}{\chi(1)}.
\]
Indeed, summing the class-multiplication formula for \(C^{-1}C\) over \(H\) replaces \(\sum_{h\in H}\overline{\chi(h)}\) by \(|H|m_\chi\); removing \(h=1\) subtracts \(|C|\), exactly the trivial-character term.

This gives a shortcut when the full centralizer fusion is unavailable: if \(H\le M<J\), **one** nontrivial constituent \(\chi\) of \(\operatorname{Ind}_M^J1\) with \(\chi(c)\ne0\) certifies a collision, since it also occurs in \(\operatorname{Ind}_H^J1\). Failure to find such a constituent for one \(M\) does not certify latinity. I cannot identify a surviving sporadic class from memory.

**3. Four-point support: reduce to simple quotients.** The following deduction from the signed-product identity narrows which classical families are worth testing. Put \(Y=\langle r,s\rangle\). The two required mixed occurrences of \(s\) must come from \(r*a\) and \(b*r\) with \(a,b\in\{p,q\}\): a mixed product involving \(s\) cannot equal \(s\), and each orientation involving \(r\) supplies at most one. Since \(L_r\) permutes the finite subquandle \(Y\), \(r*a=s\) implies \(a\in Y\). The other positive point must also lie in \(Y\). Otherwise every product between it and \(Y\) misses \(Y\) by latinity, and its square is itself. Restricting \(u^2=u\) to \(Y\) would then give an idempotent of augmentation \(-1\).

Now take any nontrivial quotient of \(Y\), writing bars for images. It is latin, and \(\bar r\ne\bar s\), since they generate it. The image of \(u\) cannot vanish: vanishing would put \(\bar a\in\{\bar r,\bar s\}\), whereas neither choice permits \(\bar r*\bar a=\bar s\). A positive-negative coincidence would therefore leave a nonzero difference of two basis elements, which is not idempotent: its square has coefficient \(+1\), not \(-1\), at the negative point. Finally, if only the two positive points coalesce, their square coefficient is at least \(4\), not \(2\), because no mixed product can hit that point. Thus **all four points stay distinct in every nontrivial quotient**. Taking a maximal proper congruence gives the claimed simple witness with the same signs.

Andruskiewitsch and Graña’s *From racks to pointed Hopf algebras* is a pre-paper source for the finite simple rack families, including twisted homogeneous racks. For this signed pattern, those families are a more targeted search space than arbitrary latin tables. The reduction does not apply to augmentation-zero idempotents of unrestricted support.
