REPORT:

**Neither `answer_P` nor `answer_notP` was proved.** Parity gluing produced an odd Boolean quintic with \(L=2\), gaining \(3/8\) over one parent and \(1/2\) over the other. The child needs only nine bits, and \(2\) is sharp for odd nine-bit quintics. It falls short of a counterexample: \(L^2=4<5\).

**Reproducible child.** Use signs \(p,t\) and seven signs \(y\) grouped into blocks of sizes \(3,2,2\). Let \(a,b,c\) count the negatives in the three blocks. A hexadecimal integer \(N\) encodes the function \(1-2\,\mathrm{bit}_{9a+3b+c}(N)\), with bit zero least significant. Define the folded tables \(g,h\) by:

| Fold | Encoding | Mean | Singleton sum |
|---|---:|---:|---:|
| \(g\) | `0x9fc020100` | \(11/16\) | \(15/16\) |
| \(h\) | `0xfeed36805` | \(-3/16\) | \(27/16\) |

Set \(G(p,y)=p\,g(py)\), \(H(p,y)=p\,h(py)\), and take \(F=G\) when \(t=p\), \(F=H\) otherwise. The last two-bit block can be shared by both arms; it need not be duplicated as in the eleven-bit search.

Here is a degree check directly from the encodings. For either negative-output indicator \(b_N(a,b,c)\), take the forward differences \(\Delta_1^u\Delta_2^v\Delta_3^w b_N(0,0,0)\) for \(0\le(u,v,w)\le(3,2,2)\) coordinatewise. Among those of total order at least five, the only nonzero entry is \((3,2,0)\), with value \(-1\) in **both** tables. These differences are the multilinear coefficients in zero-one coordinates. Thus both folds have the same sole quintic Walsh coefficient, \(-1/16\), on the first five coordinates. Odd lifting adds \(p\) only to even-degree terms. In
\[
F=(G+H)/2+tp(G-H)/2,
\]
the only quintic avoiding \(p\) cancels from the difference and survives in the average. Hence \(\deg F=5\).

The lift preserves the old singleton coefficients and adds the fold mean at \(p\). Consequently \(L(G)=13/8\), \(L(H)=3/2\), and
\[
L(F)=\tfrac12\bigl(L(g)+2\mathbb E g+L(h)\bigr)=2.
\]
In coordinate order \(p,t,\text{block}_3,\text{block}_2,\text{block}_2\), the child's singleton numerators over \(16\) are \((4,7,3,3,3,2,2,4,4)\).

**Nine-bit sharpness check.** Let \(W=\sum_{i=1}^9x_i\) and \(q(w)=\mathbb E[f\mid W=w]\). For an odd quintic, permutation averaging makes \(q\) an odd polynomial of degree at most five: each symmetrized level is a polynomial in the negative count \((9-w)/2\) of degree at most that level. On \(q=w,w^3,w^5\), direct binomial summation gives \(\mathbb E[Wq(W)]=9,225,8649\), respectively. Thus by linearity
\[
L(f)=\tfrac78q(3)+\tfrac98q(5)+\tfrac1{12}q(9)\le\tfrac{25}{12}.
\]
To round this, write \((1-f)/2=\sum_T b_T\prod_{i\in T}(1-x_i)/2\), where the \(b_T\) are integer finite differences and vanish above degree five. Taking the mean and singleton coefficients gives
\[
L(f)+w\mathbb Ef=w+\sum_T (|T|-w)2^{1-|T|}b_T.
\]
At \(w=1\) every summand is a multiple of \(1/8\), including those of degree five. Oddness gives \(\mathbb Ef=0\), so \(L(f)\le2\).

**Where gluing stalled.** A first glue of odd parents on at most five bits has sharp ceiling \(15/8\), even allowing arbitrary overlap. For a nonzero matching quintic avoiding \(p\), neither parent has room to depend on \(p\), so the child just averages their singleton sums, each at most \(\mathbb E|W_5|=15/8\). In the zero bucket, a parent using \(p\) contributes at most \(\mathbb E|2p+W_4|=9/4\) to the plus arm or \(\mathbb E|W_4|=3/2\) to the minus arm. A parent missing \(p\) has zero full quintic after padding to five bits, so its contribution is at most \(\mathbb E|W_5-\prod_{i=1}^5x_i|=3/2\). Averaging the arm bounds gives \(15/8\), attained by five-bit majority. The adaptive comparison search through depth five also stayed at \(15/8\) **when cancellation between paths was disallowed**. Re-gluing the \(L=2\) witness at its six tested pivot types found no improvement; those time-limited searches are not exclusions.

A stronger exclusion applies when the **only allowed quintic in each fold** is on one common five-set. Write its coefficient as \(a/16\), and allow up to \(k\) other bits per fold, without permutation assumptions. The certified child upper bounds were:

| \(k\) | Witness signature \(a=-1\) | Largest bound over all 33 signatures |
|---:|---:|---:|
| 3 | \(2\) | \(2\) |
| 5 | \(2\) | \(17/8\) |
| 8 | \(9/4\) | \(9/4\) |
| 12 | \(5/2\) | \(5/2\) |
| 16 | \(5/2\) | \(21/8\) |
| 31 | \(11/4\) | not computed |

For these bounds, fix the private input and enumerate the six negative-output counts on common Hamming layers. They determine the common Fourier level sums. Levels five and four are constant across private inputs; level \(r\le3\) has private degree at most \(4-r\). Hence its private-layer averages have zero forward differences of order \(5-r\). Relaxing each private layer to a distribution over the enumerated count vectors gives a linear upper bound for each arm. The numerical solver only selected multipliers: adding their dyadic approximations times the zero differences to the objective and taking a maximum on each layer checked the bounds in integer arithmetic. The final rounding uses the displayed finite-difference formula: for arm weight \(w=0,2\), the numerator \(16(L+w\mathbb E f)\) is \((5-w)a\bmod 4\).

Thus this entire matching family cannot cross \(\sqrt5\) with five private bits per arm. At eight private bits, only \(a\in\{-2,-1,0,1,2\}\) remain, and a crossing would have to attain **exactly \(9/4\)** by the same congruence. The relaxation does not assemble its layer distributions into Boolean tables, so \(9/4\) is an upper bound, not a seed. Gluing with cancellation remains open; no Lean theorem was compiled in this line.
