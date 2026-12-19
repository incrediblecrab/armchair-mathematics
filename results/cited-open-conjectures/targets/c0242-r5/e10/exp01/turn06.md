REPORT:
At \(n=8213\), **the zero vector is the only ternary solution of \(B\cdot a=H\cdot a=0\)**. This rules out a deficit-four profile at \(8214\) and, using the reported bound at \(8212\), also at \(8213\). No counterexample was found.

The exact equation \(a_0-a_1-4a_{2053}+4a_{2054}+6a_{4106}=0\) reduced the 11 mod-\(8209\) prefixes to seven. Matching two tables of \(9^4\) entries modulo \(4099\) gave exactly three folded vectors:
\[
D=0,\qquad D=\pm(4,0,-4,3,-1,-2,2,2).
\]
There were 8,875 compatible assignments. Extending through index 22 and imposing both rows modulo \(8191\) left three; both survived signs of negation as applicable, and all three passed modulo 2. Extending modulo \(4093\) gave 73 assignments, and modulo \(8179\) reduced them to exactly three seeds: \(a_0=\cdots=a_{34}=c\) for \(c\in\{-1,0,1\}\), with \(a_{4093}=\cdots=a_{4106}=0\). The exact \(2053\) equation now gives \(a_{2053}=a_{2054}\).

For each seed, let \(t\in[35,4092]\) be its first deviation from \(c\). The equality above excludes \(t=2054\), leaving 4,057 positions per sign-normalized case. The entries below count positions by the first descending-prime join at which **no** assignment remained:

| \((c,a_t)\) | Join 1 | Join 2 | Join 3 | Join 4 | Join 5 |
|---|---:|---:|---:|---:|---:|
| \((0,1)\) | 3,689 | 264 | 88 | 16 | 0 |
| \((1,0)\) | 3,687 | 265 | 88 | 16 | 1 |
| \((1,-1)\) | 3,691 | 261 | 86 | 17 | 2 |

This accounts for all 12,171 branches. As a replay checkpoint, \((c,a_t,t)=(0,1,2591)\) gave \(19{,}759{,}809\to37{,}462\to12\to0\) assignments at primes \(5591,5581,5573,5569\). With **no deviation**, the exact sum is \(B\cdot a=c\binom{8212}{4092}\), so only \(c=0\) works.

For \(8213\), a profile of degree at most \(8209\) has vanishing centered moments of orders zero and two. Rigidity therefore makes it palindromic. Its interpolant is even about \(8213/2\), so its degree is at most \(8208\); dropping the duplicated endpoint would contradict \(\Delta(8212)\le3\) for a nonconstant profile. For \(8214\), degree at most \(8210\) makes **both** overlapping restrictions to \(8213\) variables palindromic. Their reflections give \(F(k)=F(k+2)\), and \(F(0)=F(8213)\) equates the two parity classes. Thus the evidence favors the conjecture through \(8214\), not a universal proof.
