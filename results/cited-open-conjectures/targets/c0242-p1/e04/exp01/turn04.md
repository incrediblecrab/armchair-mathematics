```python
from math import comb, gcd
from collections import Counter
from time import monotonic

# Extend the three-offset search beyond width 12, without a cutoff on n or k.
# z_i = n-2k-2i > 0. Cancellation of moments e and e+2 requires the
# singleton sign to be at the middle z_a^2, so w is even and a is odd.
# For even n this would require C_a=C_0+C_w, impossible since C_a<C_w.
# For odd n write x=z_w (positive odd), D=x+2w, b=w-a and C_i=binom(n,k+i).
# The two equations are equivalent to precisely these two ratios:
# C_a/C_0 = w(x+w)(x+2w) / [b(x+b)(x+2b)]
# C_w/C_a = a(x+w+b)(x+2b) / [w(x+w)x].
# Since the second ratio must exceed 1, x^2+(w-3a)x-2a(2w-a)<0,
# which excludes x>=3w. This bounds x, NOT the translation or size.
def ratio_difference(k, D, l, h, p, q):
    # For fixed x, eliminating k from n-2k-D=0 and the ratio equation
    # gives 2^h times the cross-multiplied polynomial evaluated at
    # (n-D)/2 (up to sign). Evaluate at n=D+2k, dividing by 2^h h!.
    return q*comb(k+D-l, h) - p*comb(k+l+h, h)

def run_width(w, C, near):
    for a in range(1, w, 2):
        b = w-a
        C["odd-middle masks"] += 1
        for x in range(1, 3*w, 2):
            D = x+2*w
            p2, q2 = a*(x+w+b)*(x+2*b), w*(x+w)*x
            if p2 <= q2:
                break  # the displayed quadratic has exactly one positive root
            p1, q1 = w*(x+w)*D, b*(x+b)*(x+2*b)
            assert p1 > q1
            g1, g2 = gcd(p1,q1), gcd(p2,q2)
            E1 = (0,a,p1//g1,q1//g1)
            E2 = (a,b,p2//g2,q2//g2)
            first, second = (E1,E2) if a <= b else (E2,E1)
            C["derived x cases"] += 1

            # Each adjacent ratio (k+D-j)/(k+j+1) strictly decreases in k.
            # Thus each target can be attained at most once. Moreover
            # log(C_a/C_0) < a*D/(k+1), but log(p1/q1)>log(w/b)>=a/w;
            # hence every simultaneous root satisfies k+1 < w*D.
            lo, hi = 0, w*D-2
            while lo <= hi:
                k = (lo+hi)//2
                v = ratio_difference(k,D,*first)
                if v > 0:
                    lo = k+1
                elif v < 0:
                    hi = k-1
                else:
                    n = 2*k+D
                    C["integral first ratio in derived interval"] += 1
                    residue = ratio_difference(k,D,*second)
                    if residue:
                        near.append((n,w,a,x,k,first[1],second[1],
                                     (residue>0)-(residue<0)))
                        near.sort(reverse=True)
                        del near[6:]
                    else:
                        support = sorted([k,k+a,k+w,n-k,n-k-a,n-k-w])
                        S = tuple(sum((-1)**(v-j)*comb(n-3,v-j) for v in support
                                      if 0 <= v-j <= n-3) for j in range(4))
                        assert S == (0,0,0,0)
                        label = "constant" if len(support)==n+1 else "COUNTEREXAMPLE"
                        C[label] += 1
                        print("CERTIFICATE",label,"A",(0,a,w),"n",n,"k",k,
                              "support",support,"S",S,flush=True)
                    break

start = monotonic()
C, near = Counter(), []
for w in range(2, 513, 2):
    run_width(w,C,near)
    if w % 32 == 0 or monotonic()-start > 225:
        print("all triples complete through width",w,dict(C),
              "largest rejected single-ratio roots (n,w,a,x,k,h1,h2,sign)",near,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 225:
        break
```
