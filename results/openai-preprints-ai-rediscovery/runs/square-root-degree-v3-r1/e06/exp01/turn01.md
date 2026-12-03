```python
from math import comb, isqrt
from fractions import Fraction
from itertools import product
from collections import defaultdict

# Split 1 + m. Both signs of each block's singleton gain are allowed.
# f(k,z) = g(k) + z*h(k), k = number of minus signs in the large block.
def degree(v):
    v = list(v)
    d = -1
    for j in range(len(v)):
        if v[0]:
            d = j
        v = [y-x for x,y in zip(v,v[1:])]
    return d

def ternary_polys(m, d):
    # Enumerate exactly: one zero (d+1)st difference by meet-in-the-middle,
    # then all subsequent values are uniquely determined.
    c = [(-1)**(d+1-i)*comb(d+1,i) for i in range(d+2)]
    s = len(c)//2
    left = defaultdict(list)
    for u in product((-1,0,1), repeat=s):
        left[sum(a*b for a,b in zip(u,c))].append(u)
    for v in product((-1,0,1), repeat=len(c)-s):
        key = -sum(a*b for a,b in zip(v,c[s:]))
        for u in left.get(key, ()):
            h = list(u+v)
            while len(h) <= m:
                z = -sum(a*b for a,b in zip(c,h[-(d+1):]))
                if abs(z)>1:
                    break
                h.append(z)
            if len(h) == m+1:
                yield h

def strict(a,b,N,k,e):
    # Is there t >= 0 with (a+b*t)^2 > N^2 max(k,e+t^2)?
    # Used only with e>0 and nonnegative gains.
    delta = max(0,k-e)
    if (e*b)**2 >= delta*a*a:
        return a*a + e*b*b > N*N*e
    margin = N*N*(e+delta) - a*a - delta*b*b
    return margin<0 or (2*a*b)**2 * delta > margin**2

def run(m):
    N = 2**m
    w = [comb(m,i) for i in range(m+1)]
    S = [m-2*i for i in range(m+1)]
    # E|S+t*z| = E max(|S|,t). For each linear piece (a+b*t)/N,
    # its square minus t^2 is at most a^2/(N^2-b^2).
    cuts = []
    for v in [-1]+sorted(set(map(abs,S))):
        a = sum(c*abs(s) for c,s in zip(w,S) if abs(s)>v)
        b = sum(c for c,s in zip(w,S) if abs(s)<=v)
        if b<N:
            cuts.append(Fraction(a*a,N*N-b*b))
    D = max(cuts)
    d = (D.numerator-1)//D.denominator
    # Every nonconstant Boolean symmetric m-bit slice has degree >= k.
    # On a window of l consecutive layers, its (l-1)st difference
    # mod the prime l counts the minus layers up to a nonzero factor.
    l = max(i for i in range(2,m+2) if all(i%j for j in range(2,isqrt(i)+1)))
    k = l-1
    assert sum(c*abs(s) for c,s in zip(w,S))**2 <= k*N*N
    hist = defaultdict(int)
    refinements = checked = 0
    for h in ternary_polys(m,d):
        e = degree(h)
        hist[e] += 1
        if e<=0:
            continue
        b = abs(sum(c*x for c,x in zip(w,h)))
        zero = [i for i in range(m+1) if h[i]==0]
        a = sum(w[i]*abs(S[i]) for i in zero)
        if not a or not b or not strict(a,b,N,k,e):
            continue
        refinements += 1
        for eps in product((-1,1),repeat=len(zero)):
            g = [0]*(m+1)
            for i,z in zip(zero,eps):
                g[i] = z
            A = abs(sum(c*s*z for c,s,z in zip(w,S,g)))
            checked += 1
            if strict(A,b,N,max(e,degree(g)),e):
                print("STRICT HIT",m, g,h, A,b,N,degree(g),e,flush=True)
                return True
    print(f"1+{m}: no hit; high mixed degree cutoff {D}, "
          f"low-degree h counts {sorted(hist.items())}, "
          f"refined {refinements}, individual g checked {checked}",flush=True)
    return False

for m in range(11,24):
    if run(m):
        break
```
