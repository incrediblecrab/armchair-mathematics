```python
from collections import defaultdict
from functools import cache
from itertools import product
from math import comb, prod

# Independent calculation in the basis prod_i binom(x_i,e_i).
# A basis vector is encoded as the monomial w^e in the normalized series.
one = {(0,)*5: 1}

@cache
def homogeneous(T, n):
    if not T:
        return ((0,)*5,) if n == 0 else ()
    out = []
    for r in range(n+1):
        for e in homogeneous(T[1:], n-r):
            v = list(e)
            v[T[0]] = r
            out.append(tuple(v))
    return tuple(out)

@cache
def overlap(a,b):
    return tuple((c, comb(c,a)*comb(a,a+b-c))
                 for c in range(max(a,b),a+b+1))

def diamond(F,G):
    H = defaultdict(int)
    for a,A in F.items():
        for b,B in G.items():
            for terms in product(*(overlap(i,j) for i,j in zip(a,b))):
                H[tuple(c for c,_ in terms)] += A*B*prod(v for _,v in terms)
    return dict(H)

def leaf(m):
    T = tuple(j for j in range(5) if not m & (1<<j))
    b = len(T)-1
    return {e:comb(b,n) for n in range(b+1) for e in homogeneous(T,n)}

def to_root(p,i):
    F = one
    for m in p:
        F = diamond(F,leaf(m))
    j = (i+1)%4
    T = tuple(v for v in range(5) if v not in (i,j))
    # Identify u,v,child slack; convolve, then substitute n=sum_{v in T} x_v.
    H = defaultdict(int)
    for (a,b,u,v,h),A in F.items():
        for r in range(3):
            for e in homogeneous(T,u+v+h+r):
                t = list(e)
                t[i],t[j] = a,b
                H[tuple(t)] += A*comb(2,r)
    return dict(H)

def direct(g,k):
    tabs = []
    for p in g:
        tab = {}
        for a in range(k+1):
            for b in range(k-a+1):
                tot = 0
                for u in range(k-a-b+1):
                    for v in range(k-a-b-u+1):
                        x = (a,b,u,v)
                        tot += prod(comb(k-sum(t for z,t in enumerate(x) if m&(1<<z))
                                         +4-m.bit_count(),4-m.bit_count()) for m in p)
                tab[a,b] = tot
        tabs.append(tab)
    return sum(prod(tabs[j][x[j],x[(j+1)%4]] for j in range(4))
               for x in homogeneous(tuple(range(5)),k))

g = ((5,10,7),(),(),())
s = 8+sum(4-m.bit_count() for p in g for m in p)
F = one
for i,p in enumerate(g):
    F = diamond(F,to_root(p,i))
A = [0]*(s+1)
for e,v in F.items():
    A[sum(e)] += v
h = tuple(sum(A[j]*(-1)**(i-j)*comb(s-j,i-j) for j in range(i+1))
          for i in range(s+1))
ga = []
for i in range(s//2+1):
    ga.append(h[i]-sum(v*comb(s-2*j,i-j) for j,v in enumerate(ga)))
L = tuple(direct(g,k) for k in range(s+1))
assert h == h[::-1]
assert h == tuple(sum((-1)**j*comb(s+5,j)*L[i-j] for j in range(i+1))
                  for i in range(s+1))
print("profile,s,root support,L through middle,h,gamma:",g,s,len(F),L[:s//2+1],h,ga)

# Check the same branch transfer on profiles with repeated crossing separators,
# retaining the dependence on every root coordinate, not just on total k.
for p in ((5,10,7),(13,14),(6,11),(9,),(5,5,10,7,13,14)):
    F = to_root(p,0)
    checked = 0
    for k in range(8):
        for x in homogeneous(tuple(range(5)),k):
            a,b = x[:2]
            lhs = sum(A*prod(comb(n,j) for n,j in zip(x,e))
                      for e,A in F.items() if all(j<=n for n,j in zip(x,e)))
            rhs = 0
            for u in range(k-a-b+1):
                for v in range(k-a-b-u+1):
                    y = (a,b,u,v)
                    rhs += prod(comb(k-sum(n for j,n in enumerate(y) if m&(1<<j))
                                     +4-m.bit_count(),4-m.bit_count()) for m in p)
            assert lhs == rhs, (p,x,lhs,rhs)
            checked += 1
    print("verified conditional transfer:",p,"root compositions:",checked,flush=True)
```
