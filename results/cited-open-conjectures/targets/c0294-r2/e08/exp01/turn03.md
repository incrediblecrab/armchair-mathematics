REPORT:

**The hypothesis is true at \((c,r,k)=(5,7,3)\).** Every regular host has at least **2,265,375 of its 52,521,875** three-per-class subsets with \(W_3<6\). Each induces a Hamiltonian subgraph and therefore supports a 3-balanced cycle. This rules out a counterexample at these parameters, not to the conjecture in general.

**Cut certificate.** Write \(f(m)=(5-m)_++3(3-m)_+\). For a one-way cut \(A\to B\) after \(t\le2\) deletions, I enumerated all feasible class counts on \(A,B\), and the deleted set. For either side with class counts \(x_i\) and size \(n\), the relevant degree sum (indegrees on \(A\), outdegrees on \(B\), measured before deletion) is at most
\[
E=\binom n2-\sum_i\binom{x_i}2+nt-\sum_i x_it_i.
\]
Writing \(E=nd+h\), convexity and monotonicity of \(f\) give a side score of at least \((n-h)f(d)+hf(d+1)\). The minimum combined bounds were **14, 10, and 6** for \(t=0,1,2\), respectively. Thus \(W_3<6\) certifies 3-strong connectivity, and Yeo’s theorem gives Hamiltonicity because the largest class has size three. Clipping each vertex score at six preserves exactly the event \(W_3<6\).

**Exact transfer at \(r=7\).** Polynomial multiplication over all 24 sorted profiles of sum 14, independently checked by counting labeled triples, gave the unique maximizer \((3,3,4,4)\) for both scores:

| Vertex score | \(N_{\max}\) | Upper bound on expected total score | Certified Hamiltonian subsets |
|---|---:|---:|---:|
| Raw | 578,840 | \(347304/60025<6\) | 1,873,375 |
| Clipped at six | 574,360 | \(344616/60025<6\) | 2,265,375 |

The requested count formula is missing a factor of 35: with \(q=\binom r3\), the conditional numerator has denominator \(q^4\), but there are \(q^5\) subsets. Markov’s inequality therefore certifies \(\lceil q^5-5qN_{\max}/2\rceil\).

**The clipped expectation test stops at seven.** Re-enumerating every profile for each \(8\le r\le32\) gave the unique maximizer \((\lfloor r/2\rfloor,\lfloor r/2\rfloor,\lceil r/2\rceil,\lceil r/2\rceil)\). At \(r=8\) its clipped mean is already \(62745/9604>6\). In fact this profile defeats the mean test for **every** \(r\ge8\): for \(r=b+2u\), \(b\in\{8,9\}\), let \(D_b(u)=15N_{\rm clip}-6q^4\) at that profile. The transfer makes \(D_b\) a polynomial of degree at most 12. The minima of its 13 exact Newton coefficients \(\Delta^jD_b(0)\), \(0\le j\le12\), were respectively \(5,243,904\) and \(43,627,584\), so \(D_b(u)>0\) for every nonnegative integer \(u\).

This failure is realizable, **not a counterexample**. Index classes by \(\mathbb Z_5\) and vertices within each class by \(\mathbb Z_r\). Start with arcs from class \(i\) to \(i+1,i+2\); reverse an arc between labels \(x,y\) exactly when \((x+y)\bmod r\ge\lceil r/2\rceil\). Every vertex has the displayed profile and outdegree \(2r\). Yet choosing labels \(0,1,2\) in every class gives every selected vertex indegree and outdegree six, hence \(W_3=0\). The high mean obstructs the averaging argument, not the cycle.
