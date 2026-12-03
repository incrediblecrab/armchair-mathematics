For total Boolean functions, **the quadratic upper bound remains open as far as I know**. The largest separation I know is quadratic: some families have \(bs(f)=\Theta(s(f)^2)\). That shows a quadratic bound would be tight, not that it holds for every function.

Rubinstein’s 1995 construction illustrates the gap. Divide \(m^2\) bits into \(m\) groups of even size \(m\), and partition each group into pairs. Accept if some group has exactly two 1s forming a designated pair. The sensitivity is \(m\), but at the all-zero input each of the \(m^2/2\) disjoint pairs is a sensitive block. Ambainis and Sun improved the leading constant from \(1/2\) to \(2/3\) in 2011, without changing the exponent.

**Hao Huang proved the polynomial bound in 2019, not the quadratic one.** His signed-adjacency-matrix argument on the hypercube showed that the exact polynomial degree satisfies \(\deg(f)\le s(f)^2\). Combined with Nisan and Szegedy’s bound \(bs(f)=O(\deg(f)^2)\), this gives \(bs(f)=O(s(f)^4)\). I don’t know of a later proof of the quadratic bound or a superquadratic counterexample.

CUTOFF: June 2024
