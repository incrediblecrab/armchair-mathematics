```python
from collections import Counter
from itertools import accumulate
from math import prod
from time import monotonic

# Test the SAME rectangle coefficient after removing a common positive
# factor. This makes the growing-r, finite-k strips much shorter.
#
# The two-variable Cauchy kernel gives C = H' * sum_s ell_s f_s, where
# H'=[r]!^2 prod_{j=1}^r [r+k+j], and f_s is the y1^(2r+s)y2^(r-s)
# coefficient of s_(r^3)((y1+y2)(1+...+q^(k-1))). The inverse row is
# ell_0=1 and, for 1<=s<=min(k,r),
# ell_s=(-1)^s q^binom(s,2) {k choose s}_q [r+2s]
#            * prod_{j=1}^{s-1}[r+j] / prod_{j=1}^s[r+k+j].
# At s=k the last denominator cancels with [r+2s]. Hence, with
# L=min(r,k-1), F=[r]!^2 prod_{j=L+1}^r [r+k+j] divides C in Z[q].
# Compute C/F by the three grouped branching strips, independently of
# this inverse-row formula. Check polynomial termination and reciprocity.
def interval(c, a, n, h):
    for j in range(a, a+n):
        c[j] += h

def times(p, f):
    for j,h in f.items():
        if not h or j >= len(p):
            continue
        assert j > 0
        if h > 0:
            for _ in range(h):
                p[j:] = [a-b for a,b in zip(p[j:],p)]
        else:
            for _ in range(-h):
                if j == 1:
                    p = list(accumulate(p))
                else:
                    for i in range(j,len(p)):
                        p[i] += p[i-j]
    return p

def strip(r,a,b,k):
    # Old cells in changed rows outside the two new column intervals.
    f = Counter()
    for i,old,new in ((0,a,2*r),(1,b,r)):
        if old == new:
            continue
        for lo,hi,leg in ((1,b,1-i),(r+1,old,0)):
            for col in range(lo,hi+1):
                u,v = old-col,new-col
                f[u+k*(leg+1)] += 1
                f[v+1+k*leg] += 1
                f[u+1+k*leg] -= 1
                f[v+k*(leg+1)] -= 1
    return f

def core(r,k):
    L = min(r,k-1)
    F = Counter()
    interval(F,1,r,2)
    interval(F,r+k+L+1,r-L,1)
    h = Counter()
    interval(h,k,r,2)
    interval(h,r+2*k,r,1)
    h.subtract(F)
    D = sum((j-1)*v for j,v in h.items())
    h[1] -= sum(h.values())
    top = D+6
    ans = [0]*(top+1)
    for i,j,sgn in ((r,r,1),(r+1,r,-1),(r+1,r+1,1)):
        for a in range(r,2*r+1):
            b = i+j-a
            if not (0 <= b <= r and b <= j <= i <= a):
                continue
            f = strip(r,a,b,k)
            m,l = i-b,j-b
            interval(f,1,a-b,1)
            interval(f,k,a-b,-1)
            f[m-l+1] += 1
            interval(f,k,m,1)
            interval(f,k-1,l,1)
            interval(f,1,m+1,-1)
            interval(f,1,l,-1)
            term = times([1]+[0]*(top-l), f)
            if sgn == 1:
                ans[l:] = [a+b for a,b in zip(ans[l:],term)]
            else:
                ans[l:] = [a-b for a,b in zip(ans[l:],term)]
    ans = times(ans,h)
    assert not any(ans[D+1:]), (r,k,"tail",ans[D+1:])
    ans = ans[:D+1]
    assert ans == ans[::-1] and not any(ans[:r]) and ans[r] == 1
    return ans,F

# Check the general inverse-row calculation against the paper's Lemma
# 3.6 at exact integer q. This also checks the arbitrary-k factor F.
from fractions import Fraction
from functools import lru_cache
def inversecheck(r,k,Q):
    def qi(i): return (Q**i-1)//(Q-1)
    @lru_cache(None)
    def g(j):
        return Fraction(prod(qi(k+i) for i in range(j)),prod(qi(i+1) for i in range(j)))
    E = [Fraction(1)]
    for s in range(1,min(r,k)+1):
        gb = Fraction(prod(qi(k-i) for i in range(s)),prod(qi(i+1) for i in range(s)))
        E.append((-1)**s*Q**(s*(s-1)//2)*gb*qi(r+2*s)*
                 Fraction(prod(qi(r+i) for i in range(1,s)),
                          prod(qi(r+k+i) for i in range(1,s+1))))
    for j in range(r+1):
        assert sum(E[s]*g(j-s)*g(r+j+s) for s in range(min(j,len(E)-1)+1)) == (j==0)*g(r+2*j)
for r,k in ((3,2),(4,7),(15,4),(24,11),(21,30)):
    for Q in (2,3):
        inversecheck(r,k,Q)

start = monotonic()
stats = Counter()
cases = ([(r,k) for r in (18,24,32,48,64) for k in (3,4,5,8,12,16)]
         + [(r,k) for r in (80,120,160,240,320) for k in (4,5,8)]
         + [(r,k) for r,k in ((24,24),(36,36),(48,48),(64,64),(96,32),(128,32))])
done = []
for r,k in cases:
    if monotonic()-start > 210:
        break
    p,F = core(r,k)
    done.append((r,k))
    part = p[r:len(p)-r]
    stats["core degrees"] += len(p)
    stats["core positive"] += sum(x>0 for x in part)
    stats["core internal zeros"] += part.count(0)
    if min(part) < 0:
        D = len(p)-1 + sum((j-1)*m for j,m in F.items())
        F[1] -= sum(F.values())
        whole = times(p+[0]*(D+1-len(p)),F)
        assert whole == whole[::-1]
        print("negative core, NOT itself a counterexample:",r,k,part.index(min(part))+r,min(part),
              "actual negative count:",sum(x<0 for x in whole),flush=True)
        if min(whole) < 0:
            d = next(i for i,v in enumerate(whole) if v<0)
            print("COUNTEREXAMPLE r,k,d,C =",r,k,d,whole[d],flush=True)
            break
    if r in (32,64,160,320) and k in (4,8,64):
        print("r,k,core degree, min on support, center, core(1):",
              r,k,len(p)-1,min(part),p[(len(p)-1)//2],sum(p),flush=True)
print("completed (r,k):",done)
print("exact totals:",dict(stats),"seconds:",round(monotonic()-start,1))
```
