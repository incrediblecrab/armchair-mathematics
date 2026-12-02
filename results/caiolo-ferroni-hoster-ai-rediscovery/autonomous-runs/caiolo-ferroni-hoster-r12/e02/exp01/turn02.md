REPORT:

No counterexample occurs in the requested sweep. All **260 dual Chow polynomials** from the 130 matched Pappus/non-Pappus pairs, of dual ranks 9 through 19, have only **simple, strictly negative zeros**. This rules out the proposed counterexamples in the tested range, not for arbitrary expansion sizes or arbitrary matroids.

I computed \(H^*\) by the top-column recurrence on complements of coloop-free primal submultisets, weighting each transition \(U\to T\) by \(\prod_i\binom{u_i}{t_i}\) and using the difference of their primal nullities as the rank gap. For every resulting gamma polynomial \(G\), the exact Sturm certificate for \(Q=G/\gcd(G,G')\) was
\[
(\deg G,\deg Q,V(-\infty),V(0))=(m,m,m,0),
\qquad m=\lfloor(r-1)/2\rfloor.
\]
Degrees \(m=4,5,6,7,8,9\) occurred respectively \(24,36,36,24,9,1\) times **per template**. Thus every \(G\) has \(m\) distinct negative roots. Each lifts to two distinct negative reciprocal roots of \(H^*\), with one additional simple root at \(-1\) when \(r\) is even.

Relaxing \(789\) **strictly increased every gamma coefficient in all 130 pairs**, with constant-term increase exactly \(abc\), but never produced a Sturm deficit. For example, at \((a,b,c)=(2,2,2)\), the two gamma polynomials in ascending coefficient order were
\[
\begin{aligned}
G_{\rm Pappus}&:\ (116,\ 41319,\ 757615,\ 1821658,\ 352541),\\
G_{\rm non\text{-}Pappus}&:\ (124,\ 44971,\ 830833,\ 2006815,\ 389729).
\end{aligned}
\]
Both had Sturm variations \((4,0)\).
