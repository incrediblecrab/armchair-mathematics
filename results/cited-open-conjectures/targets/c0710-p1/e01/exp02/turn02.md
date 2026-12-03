REPORT:

No counterexample: for every integer \(t\ge1\), the progression \(1+120n\) reaches its \((4t+1)\)-st square exactly \(t(3t-1)/2\) terms later than \(1+24n\).

The exact certificate is the root count. For step \(120\), the positive roots are \(1,11,19,29\bmod 30\); for step \(24\), they are \(1,5,7,11\bmod 12\). After \(t\) blocks of four roots, the next roots are therefore \(30t+1\) and \(12t+1\). Converting each root \(x\) to its first included length \(N=1+(x^2-1)/q\) gives
\[
N_{120}=1+\frac{15t^2+t}{2},\qquad N_{24}=1+6t^2+t.
\]
Their difference is positive and grows quadratically; their ratio tends to \(5/4\), corresponding to a square-count coefficient smaller by a factor of \(2/\sqrt5\).

For \(t=3\), step \(120\) first reaches 13 squares at \(N=70\), while the benchmark reaches 13 at \(N=58\). The tie at \(N=70\) is not a counterexample. This rules out every proposed target count \(k=4t+1\) for this progression, without settling the general conjecture.
