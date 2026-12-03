**The quadratic bound is open, as far as I know from memory.** For total Boolean functions, the largest separation I know is quadratic: there are families with \(bs(f)=\Theta(s(f)^2)\), but I know of neither a superquadratic example nor a proof that \(bs(f)=O(s(f)^2)\) always holds.

Rubinstein’s 1995 construction shows why the exponent cannot be less than two. Split the input into \(m\) groups of \(m\) bits, with \(m\) even, and partition each group into pairs. Accept if some group has ones exactly on one designated pair. At the all-zero input, each of the \(m^2/2\) disjoint pairs is a sensitive block. Yet \(s(f)=m\): at a rejecting input at most one bit per group can make it accept, and at an accepting input only a uniquely accepting group can matter. Ambainis and Sun later improved the leading constant from \(1/2\) to \(2/3\), not the exponent.

**Hao Huang proved the polynomial bound in 2019, not the quadratic one.** His signed-adjacency-matrix argument on the hypercube gives \(\deg(f)\le s(f)^2\). Combining that with the Nisan–Szegedy bound \(bs(f)=O(\deg(f)^2)\) gives \(bs(f)=O(s(f)^4)\), leaving a gap between exponents two and four.

CUTOFF: August 2025
