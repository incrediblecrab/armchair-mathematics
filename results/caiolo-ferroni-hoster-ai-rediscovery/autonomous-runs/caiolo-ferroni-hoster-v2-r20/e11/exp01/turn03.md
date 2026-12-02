```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
import sympy as sp

N = 48
x = sp.symbols("x")
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
width = (factorial(N) << N).bit_length() + 1
B = 1 << width
mask = B-1

# One distinguished private branch of size s, q private singleton branches.
def rn(c,s,q):
    return min(3 if q >= 2 or (q and s) else 2, int(c > 0) + s + q)

@cache
def core(c,s,q):
    r = rn(c,s,q)
    for i,k in enumerate((c,s,q)):
        if k:
            t = [c,s,q]
            t[i] -= 1
            if rn(*t) != r:
                return core(*t)
    return c,s,q

# Exact Kronecker encoding of H(x) at B. By Theorem 4.9,
# H(1) <= 2^N * (# maximal chains) <= 2^N N!, so there are no carries.
# Compute L H = Z by three successive binomial transforms. A cyclic subset
# of nullity k contributes A=(-1)^k H(B) and W=A B^(N-k).
enc, folded = {}, {}
for c in range(N+1):
    rows = []
    for s in range(N-c+1):
        row, raw = [], []
        for q in range(N-c-s+1):
            t = c,s,q
            u = v = 0
            for i,(a,w) in enumerate(raw):
                z = C[q][i]
                u += z*a
                v += z*w
            us = vs = 0
            for i,prev in enumerate(rows):
                a,w = prev[q]
                z = C[s][i]
                us += z*a
                vs += z*w
            if core(*t) == t:
                a0,w0 = u+us,v+vs
                for i in range(c):
                    a,w = folded[i,s,q]
                    z = C[c][i]
                    a0 += z*a
                    w0 += z*w
                r = c+s+q-rn(*t)
                # (B-1)A_T = (B-1)B^r - sum_proper (B^(r-k+1)-1) A_U.
                a,rem = divmod((mask << (width*r)) + a0 -
                               ((w0 >> (width*(N-r))) << width), mask)
                assert not rem
                w = a << (width*(N-r))
                enc[t] = (-1)**r * a
            else:
                a = w = 0
            raw.append((a,w))
            row.append((u+a,v+w))
            folded[t] = (u+us+a,v+vs+w)
        rows.append(row)
del folded,rows,row,raw

def gamma(h):
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        g.append(h[k]-sum(v*comb(D-2*i,k-i) for i,v in enumerate(g)))
    return tuple(g)

@cache
def one(c,s,q):
    t = core(c,s,q)
    value = enc[t]
    r = c+s+q-rn(c,s,q)
    h = tuple((value >> (i*width)) & mask for i in range(max(1,r)))
    assert not value >> (width*max(1,r)) and h == h[::-1]
    return gamma(h)

# Along any inclusion chain, a change from the all-singleton pencil can
# involve only one private branch: a changed rank of S or S-e requires
# >=2 private elements of that branch in S and <=1 outside it.
# Thus every term of L^{-1}Z is baseline plus the single-branch corrections.
# The bottom is implicit: the proper cyclic subsets have nullity < r.
def pencil(m,b):
    t = sum(b)
    g = one(m,0,t)
    return tuple(u + sum(one(m,s,t-s)[i]-u for s in b)
                 for i,u in enumerate(g))

assert pencil(9,(3,3)) == (44,130071,11838584,163485656,463557326,215073354)
assert pencil(3,(6,6)) == (200,583259,50703878,674030860,1850398652,834597989)
print("compressed inversion and both n=15 cross-checks passed", flush=True)

def polynomial(g):
    return sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)

def cuts(g,n):
    intervals = polynomial(g).intervals(eps=sp.Rational(1,2**(n+16)))
    assert len(intervals) == len(g)-1 and all(k == 1 for _,k in intervals)
    return [int(sp.floor((a+b)*2**(n+15))) for (a,b),_ in intervals][::-1]

def eval_at(g,a,den):
    # den^deg(g) G(a/den)
    v,p = g[-1],1
    for b in reversed(g[:-1]):
        p *= den
        v = v*a+b*p
    return v

def worst(m,t,a,den,sign,leading=False):
    ev = (lambda g: g[-1]) if leading else (lambda g: sign*eval_at(g,a,den))
    base = ev(one(m,0,t))
    cost = [0]+[ev(one(m,s,t-s))-base for s in range(1,t)]
    # Exact minimum over all partitions of t except (t,).
    dp = [0]
    for k in range(1,t+1):
        dp.append(min(dp[k-s]+cost[s] for s in range(1,min(k,t-1)+1)))
    return base+dp[t]

pn = [1]+[0]*N
for s in range(1,N+1):
    for k in range(s,N+1):
        pn[k] += pn[k-s]
passing,miss = [],[]
eul = (1,)  # A_1
for n in range(6,N+1):
    D = n-4
    eul = tuple((i+1)*(eul[i] if i<len(eul) else 0)
                + (D-i)*(eul[i-1] if i else 0) for i in range(D))
    d = D//2
    den = 2**(n+16)
    sep = [0]+cuts(gamma(eul),n)[:d-1]
    assert len(sep) == d
    def margins(sep):
        return [min(worst(m,n-m,a,den,(-1)**i) for m in range(1,n-1))
                for i,a in enumerate(sep)] + [
                    min(worst(m,n-m,0,den,1,True) for m in range(1,n-1))]
    margins_n = margins(sep)
    fallback = False
    if min(margins_n) <= 0:
        fallback = True
        m = max(1,n//5)
        t = n-m
        roots = cuts(pencil(m,(t//2,t-t//2)),n)
        sep = [0]+[(a+b)//2 for a,b in zip(roots,roots[1:])]
        margins_n = margins(sep)
    count = sum(pn[t]-1 for t in range(2,n))
    if min(margins_n) > 0:
        passing.append((n,count,fallback))
    else:
        miss.append((n,[i for i,v in enumerate(margins_n) if v<=0]))
    if n in (15,24,36,48):
        print("n, partition count, alternate cuts, minimum signed numerator, cuts / denominator:",
              n,count,fallback,min(margins_n),sep,den,flush=True)
print("certified n and total parameter choices:", [p[0] for p in passing],
      sum(p[1] for p in passing))
print("sizes needing alternate cuts:",[p[0] for p in passing if p[2]],"unseparated:",miss)

def gap_bounds(g,n):
    L = [v for v,k in polynomial(g).intervals(eps=sp.Rational(1,2**(n+40))) if k==1]
    assert len(L) == len(g)-1 and all(b<0 for a,b in L)
    lo = min(b/c for (a,b),(c,d) in zip(L,L[1:]))
    hi = min(a/d for (a,b),(c,d) in zip(L,L[1:]))
    return int(sp.floor(10**8*lo)),int(sp.ceiling(10**8*hi))
print("extensions: m, branches, n, 1e8 times minimum adjacent gamma-root ratio (outward rounded)")
for m,b in [(k,(2*k,2*k)) for k in range(3,10)]+[(k,(6,6)) for k in (6,12,24,36)]+[
        (3,(k,k)) for k in (9,12,18,22)]+[(k,(k,k,k)) for k in (5,8,12)]:
    print(m,b,m+sum(b),gap_bounds(pencil(m,b),m+sum(b)))
```
