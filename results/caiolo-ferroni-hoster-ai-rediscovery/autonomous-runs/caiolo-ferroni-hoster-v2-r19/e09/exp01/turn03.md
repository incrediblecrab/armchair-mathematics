```python
from math import comb, factorial
from functools import cache
from fractions import Fraction
from collections import Counter
import sympy as sp

L = 48
C = [[comb(i,j) for j in range(i+1)] for i in range(L+1)]
bits = (factorial(L) << L).bit_length() + 2
B = 1 << bits
z = sp.Symbol("z")

# At fixed central size a and peripheral total m, use controls with one
# b-point petal and m-b singleton petals. The baseline has all singletons.
# This baseline still has the entire a-element parallel class.
#
# Justification for combining these controls: expand Q^{-1}R in strict
# chains. For an interior flat with complement Y its rank and flat test
# read only rk_N(Y) and rk_N(Y-e). Changing the baseline partition can
# affect these values only if Y has >=2 points on one merged petal and
# <=1 peripheral point outside it. A nested chain can meet this condition
# for at most one merged petal: its two points persist in all larger sets.
# Thus each individual chain weight equals its baseline weight plus the
# sum of the single-merge differences. Interior flats can be enumerated
# by positive, nonfull rank so this also handles loops in the dual.
def rk(a,b,s):
    return min(int(a>0)+b+s, 1+min(2,int(b>0)+s))

@cache
def core(a,b,s):
    r = rk(a,b,s)
    for i,t in enumerate((a,b,s)):
        if t:
            y = [a,b,s]
            y[i] -= 1
            if rk(*y) < r:
                return core(*y)
    return a,b,s

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = h[:d//2+1]
    for i in range(len(g)):
        for j in range(1,len(g)-i):
            g[i+j] -= g[i]*C[d-2*i][j]
    return tuple(g)

def transform(prior, size, d):
    u = v = 0
    for w,(e,f,g) in zip(C[size],prior):
        u += w*f
        v += (w*g) << (bits*(d-e))
    return u,v

# Factor the three-coordinate orbit-binomial transform one axis at a time.
# For cyclic Y write v_Y=(-1)^d H_Y(B), d=nullity(Y); for other Y put v_Y=0.
# U sums v_Z and V sums B^(d-nullity(Z))v_Z over proper labeled subsets.
# The recurrence is just QH*=R after multiplying by (-1)^d.
controls = {}
low = {}
stage2 = {}
for s in range(L+1):
    stage1 = {}
    for b in range(L-s+1):
        col = []
        for a in range(L-s-b+1):
            n = a+b+s
            r = rk(a,b,s)
            d = n-r
            u1,v1 = transform(col, a, d)
            row1 = stage1.setdefault(a,[])
            u2,v2 = transform(row1, b, d)
            row2 = stage2.setdefault((b,a),[])
            u3,v3 = transform(row2, s, d)
            u,v = u1+u2+u3, v1+v2+v3
            q,rem = divmod((v << bits)-u,B-1)
            assert rem == 0
            value = (1 << (bits*d)) - q
            key = (a,b,s)
            cyclic = core(*key) == key
            assert bool(value) == cyclic
            col.append((d,value,value))
            row1.append((d,u1+value,v1+value))
            row2.append((d,u1+u2+value,v1+v2+value))
            packed = (-1)**d * value
            if cyclic and r < 3:
                low[key] = packed
            if a and r == 3 and b != 1 and n >= 6:
                if not cyclic:
                    packed = low[core(*key)]
                h = []
                for i in range(d):
                    h.append(packed & (B-1))
                    packed >>= bits
                assert not packed
                g = gamma(h)
                assert min(g) > 0
                controls[n,a,b] = g
    if s in (0,10,20,30,40,L):
        print("Orbit transfer: singleton petals through",s,"controls",len(controls),flush=True)

def assembled(a,p):
    n = a+sum(p)
    g = controls[n,a,0]
    return tuple(g[i]+sum(controls[n,a,b][i]-g[i] for b in p if b>1)
                 for i in range(len(g)))

assert assembled(9,(3,3)) == (44,130071,11838584,163485656,463557326,215073354)
assert assembled(9,(3,2,1)) == (63,184292,16632610,228245220,643901356,297472550)
assert assembled(1,(11,3)) == (140,438210,39717848,541378179,1512257012,691056480)

def weights(gdeg,t):
    u,v = t.numerator,t.denominator
    return tuple(u**i*v**(gdeg-i) for i in range(gdeg+1))

def dot(g,w):
    return sum(a*b for a,b in zip(g,w))

def euler_cuts(d,eul):
    m = d//2
    if m <= 1:
        return []
    f = gamma(eul)
    k = len(f)-1
    # Isolate all Eulerian gamma roots by exact grid signs; do not use
    # expensive general Sturm isolation to obtain approximate separators.
    grid = [Fraction(-i,16) * Fraction(2)**e
            for e in range(14,-d-7,-1) for i in range(31,15,-1)]
    found = []
    last = grid[0]
    sl = dot(f,weights(k,last))
    for t in grid[1:]:
        st = dot(f,weights(k,t))
        if not st:
            found.append(t)
        elif sl*st < 0:
            lo,hi = last,t
            slo = sl
            for _ in range(24):
                mid = (lo+hi)/2
                sm = dot(f,weights(k,mid))
                if not sm:
                    lo = hi = mid
                    break
                if sm*slo > 0:
                    lo = mid
                else:
                    hi = mid
            found.append((lo+hi)/2)
        last,sl = t,st
    assert len(found) == k and found == sorted(found), (d,k,len(found))
    return found[-(m-1):]

def partition_count(m):
    ways = [1]+[0]*m
    for b in range(1,m+1):
        for j in range(b,m+1):
            ways[j] += ways[j-b]
    return ways[-1]-1  # at least two petals

eul = [1]
total = bad = 0
for d in range(1,L-3):
    n = d+4
    if n >= 6:
        k = d//2
        cuts = euler_cuts(d,eul)
        tests = [(1,)+(0,)*k, (0,)*k+(1,)]
        tests += [tuple((-1)**(k-1-i)*w for w in weights(k,t))
                  for i,t in enumerate(cuts)]
        count = misses = 0
        for a in range(1,n-1):
            m = n-a
            base = controls[n,a,0]
            vals = {b:controls[n,a,b] for b in range(2,m)}
            passed = True
            for j,w in enumerate(tests):
                ref = dot(base,w)
                delta = {b:dot(g,w)-ref for b,g in vals.items()}
                # Exact minimum signed evaluation over all integer petal
                # partitions of m with no part m. Unused capacity is singletons.
                dp = [0]
                prev = [0]
                for h in range(1,m+1):
                    best,step = dp[-1],1
                    for b in range(2,min(h,m-1)+1):
                        v = dp[h-b]+delta[b]
                        if v < best:
                            best,step = v,b
                    dp.append(best)
                    prev.append(step)
                if ref+dp[-1] <= 0:
                    passed = False
                    if misses == 0:
                        p = []
                        h = m
                        while h:
                            p.append(prev[h])
                            h -= prev[h]
                        g = assembled(a,p)
                        f = sp.Poly.from_list(list(reversed(g)),z,domain=sp.ZZ).sqf_part()
                        neg = f.count_roots(-sp.oo,0)
                        print("Separator miss:",(a,p),"test",j,"square-free degree",
                              f.degree(),"Sturm negative roots",neg,flush=True)
                        if neg != f.degree():
                            print("COUNTEREXAMPLE:",(a,p),"gamma ascending",g,
                                  "Sturm positive",f.count_roots(0,sp.oo),flush=True)
                            raise SystemExit
                    misses += 1
                    break
            if passed:
                count += partition_count(m)
        total += count
        bad += misses
        print("n",n,"all-partition profiles certified",count,
              "uncertified central sizes",misses,"cumulative",total,flush=True)
    eul = [(i+1)*(eul[i] if i<d else 0)+(d+1-i)*(eul[i-1] if i else 0)
           for i in range(d+1)]
print("Complete:",total,"profiles certified; uncaptured (n,a) pairs:",bad)
```
