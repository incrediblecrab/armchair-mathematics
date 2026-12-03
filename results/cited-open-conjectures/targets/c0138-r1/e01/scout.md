I know **no certified counterexample** from the pre-2026 literature. The first source I would check is the tables of high-quality \(abc\) triples: every witness must pass their quality filter, and Reyssat’s classical example gives an exact control for all three proposed searches.

1. **Run the \(abc\) tables backwards.** Bart de Smit’s tables and Abderrahmane Nitaj’s collections are useful starting points. In a hit, \(|d|\le P<M^{2/3}<M\), so the sorted triple necessarily has \(a=|d|\) and \(b=M\). Since \(\operatorname{rad}(abc)\mid P\), an exact first filter is \(b^2>\operatorname{rad}(abc)^3\). For each surviving row, try **both** \(b\) and \(c\) as \(p^s\); from the other term \(T\), extract the largest \(q\) with \(q^s\mid T\). Reyssat’s \(2+109\cdot3^{10}=23^5\) shows why the final presentation test matters: it gives \(q=9\), \(d=2\), and
   \[
   R=\frac{(109\cdot3^{10})^2}{(2\cdot23\cdot109\cdot9)^3}
     =\frac{4{,}782{,}969}{10{,}609{,}624}<1.
   \]
   I would not treat absence from a collection as an exclusion without a documented completeness range.

2. **Use a size threshold for the exceptional partial quotient.** Brent, van der Poorten and te Riele’s *A comparative study of algorithms for computing continued fractions of algebraic numbers* is directly relevant computational prior art. For \(\alpha=k^{1/s}\), a hit at convergent \(p_n/q_n=p/q\) requires
   \[
   a_{n+1}+2>\frac1{q^2|\alpha-p/q|}>skM^{1/3}.
   \]
   The first inequality is the continued-fraction error formula. For the second, factor \(p^s-(q\alpha)^s\): the sum multiplying \(p-q\alpha\) is at least \(sM^{1-1/s}\); then use \(|d|<M^{2/3}/(pkq)\) and \(p\ge M^{1/s}\). The control has next coefficient **77,733** after \([2;1,1,4]=23/9\): the fractions \((23t+5)/(9t+2)\) for \(t=77733,77734\) bracket \(109^{1/5}\), as can be checked by fifth powers. Thus even a five-digit coefficient can fall short. Roth’s theorem implies only finitely many hits for each fixed irrational \(\alpha\) and fixed \(s\), not an effective denominator cutoff.

3. **Use binomial Thue equations and singular modular roots for small defects.** Michael Bennett’s work on \(\lvert Ax^n-By^n\rvert=1\) is relevant to the unit-defect slice; Tzanakis and de Weger’s methods apply to fixed irreducible Thue forms and fixed nonzero defects. For the search where \(k\) varies, Hensel lifting and CRT are more direct. An exact regression case outside the radicand scan is
   \[
   63^4-61{,}535\cdot4^4=1.
   \]
   Here \(63<4^3\), and \(63\) is a fourth root of \(1\bmod 256\) that is **not** \(\pm1\bmod 256\). A simple-root-only lift misses it because the derivative is even. This is a branch-coverage check, not a gain counterexample.

4. **For sparse \(T\), use Pell equations and Catalan’s theorem on the slices they actually cover.** For even \(s\), write \(T=hY^2\) with \(h\) squarefree. At fixed \(h,d\), the generalized Pell equation \(X^2-hY^2=d\) gives an independent way to generate candidates; retain only \(X=p^{s/2}\) and \(Y\) with the required support. For any \(s\ge4\), if \(|d|=1\) and \(T\) is itself a nontrivial perfect power, Mihăilescu’s theorem excludes a hit outright: the only consecutive nontrivial perfect powers are \(8,9\), whereas \(p^s\ge16\) in a hit. Neither observation requires assuming the defect is smooth.

These give exact filters and two reproducible controls. Neither control has \(M^2>P^3\), and I know no literature result that excludes such a margin throughout the proposed higher-degree search.
