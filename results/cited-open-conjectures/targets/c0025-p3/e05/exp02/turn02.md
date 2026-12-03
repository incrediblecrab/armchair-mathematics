REPORT:

**No counterexample.** For \(\mathrm{PSU}_n(2)\) acting on unordered orthogonal frames of nonsingular lines, the exact derangement proportion increases at every step from \(n=4\) to \(n=12\). The minimum is attained in the degree-\(40\) action:
\[
\delta=\frac{10044}{25920}=\frac{31}{80}
=\frac{89}{325}+\frac{591}{5200}.
\]
This rules out all nine proposed actions, not a counterexample elsewhere.

| \(n\) | Determinant-one \(\mathrm{GU}_n(2)\)-classes fixing a frame | Exact \(\delta\) |
|---:|---:|---:|
| 4 | 16 | \(31/80\) |
| 5 | 33 | \(2819/5280\) |
| 6 | 66 | \(164503/236544\) |
| 7 | 125 | \(17029338521/21970206720\) |
| 8 | 231 | \(677378290333/800343244800\) |
| 9 | 412 | \(98821512551669561/109000347195801600\) |
| 10 | 720 | \(60002017026821383468133/64228236584431701196800\) |
| 11 | 1227 | \(504170973344316005935046801/526414627046002223008972800\) |
| 12 | 2056 | \(136077225812653443575577558579281/140152630304727631853908918272000\) |

An element fixes an **unordered** frame exactly when it is conjugate into the monomial stabilizer. I enumerated labeled cycle types with label product one and deduplicated the companion blocks \(X^k-a\) by their elementary divisors, retaining Jordan block sizes. Each resulting class contributed \(3/|C_{\mathrm{GU}_n(2)}(x)|\) to \(1-\delta\): the factor three normalizes by \(|\mathrm{SU}_n(2)|\), and quotienting by its center leaves the proportion unchanged. The frame indices at \(n=4,5\) were \(40,1408\), respectively.

For an exact check of the closest case, the 16 covered classes at \(n=4\) had full unitary centralizer orders, with repetitions,
\[
24,27,27,36,54,108,108,162,216,216,288,324,1728,1944,1944,77760.
\]
Three times the sum of their reciprocals is \(49/80\), giving the stated \(31/80\) derangements.
