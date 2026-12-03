**As far as I know, the quadratic bound is open for total Boolean functions.** The largest separation I know is quadratic, not superquadratic. Rubinstein’s 1995 construction has \(bs(f)=s(f)^2/2\): on the all-zero input, each of many disjoint pairs is a sensitive block, even though no single bit is sensitive there. Ambainis and Sun improved the constant in 2011, constructing a family with \(bs(f)=\tfrac23s(f)^2-\tfrac13s(f)\). Neither construction contradicts an \(O(s(f)^2)\) upper bound.

Hao Huang proved the **polynomial** sensitivity conjecture in 2019, not the quadratic bound. His hypercube theorem implies \(\deg(f)\le s(f)^2\), where \(\deg(f)\) is the exact real polynomial degree. Combining this with Nisan and Szegedy’s \(bs(f)=O(\deg(f)^2)\) gives \(bs(f)=O(s(f)^4)\). I don’t know of a proof closing that gap or a counterexample to the quadratic bound.

CUTOFF: June 2024
