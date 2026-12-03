REPORT:
**No counterexample in the specified family for \(0\le n<2^{20}\).** Reyssat’s \((h,j,C,m,n,s)=(23,3,109,5,10,5)\) was the unique presentation with gain above \(7/5\) under either numerator convention. Here \(23^5-109\cdot9^5=2\), and \(23/9\) is a convergent since \(\lvert23/9-109^{1/5}\rvert<2/9^5<1/(2\cdot9^2)\). The best original-definition gain and its exact threshold certificate are
\[
G=\frac{\log 6436341}{\log 45126},\qquad
\frac{6436341^2}{45126^3}=\frac{4782969}{10609624}<1.
\]
Using the larger numerator gives \(6436343^2/45126^3=3404825447/7552609128<1\) as well.

For \(n<64\), the two bracketing powers yielded **1,057,212 presentations**. For \(64\le n<2^{20}\), certified logarithm intervals and the congruence sieve found **44,464 of 44,660 prime-choice dyadic blocks empty**. The remaining 196 exponent pairs gave 916 presentations, of which 363 were convergents. The largest surviving \(n\) was 9,832. The best large-block gain came instead at \(n=75\): \(p/q=9/8,\ k=19,\ s=25\), with exact gain
\[
\frac{\log(19\cdot8^{25})}{\log\!\bigl(1368(9^{25}-19\cdot8^{25})\bigr)}
\approx1.031452102.
\]
Every other large-block survivor had original-definition gain below 1.

The sieve also certifies that it did not discard a better gain. Write \(U=\max(h^m,Cj^n)\). Gain above \(7/5\) under either convention requires \(P<U^{5/7}\), so \(x=|d|/U<U^{-2/7}/4\) because \(pkq\ge4\). Thus \(|m-nr-\theta|=-\log(1-x)/\log h<U^{-2/7}<1\), forcing a bracketing power. For \(n\ge N\ge64\) this residual is below \(2^{-2n/7}<N^{-2}\), the tested cutoff. This rules out the hypothesis as a source of counterexamples in the searched range, not in general.
