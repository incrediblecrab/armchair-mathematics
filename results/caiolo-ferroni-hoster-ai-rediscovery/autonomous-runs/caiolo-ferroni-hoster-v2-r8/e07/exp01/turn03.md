```python
from itertools import combinations
from math import comb, gcd
from fractions import Fraction as F
from collections import Counter

# Independent coefficientwise recurrence on individual flats, without orbit
# grouping: use mu, reversed characteristic kernel, and reduced-kernel inversion.
def direct(n, k, s):
    E, H = (1 << n) - 1, (1 << s) - 1
    def rk(J):
        return min(k, min(k-1, (J & H).bit_count()) + (J & (E ^ H)).bit_count())
    r = n-k
    ranks = [f.bit_count() - k + rk(E ^ f) for f in range(E+1)]
    flats = sorted((f for f in range(E+1)
                    if all(ranks[f | 1<<i] > ranks[f]
                           for i in range(n) if not f >> i & 1)),
                   key=lambda f:(ranks[f], f))
    assert flats[0] == 0 and flats[-1] == E
    # Row [0,f] of H* = -bar(K)^(-1), using H* bar(K) = -I.
    h = {}
    mu = {}
    for j,f in enumerate(flats):
        below = [e for e in flats[:j] if e & f == e]
        out = [0]*max(1,ranks[f])
        for e in reversed(below):
            middle = [v for v in below if v & e == e]
            mu[e,f] = -sum(mu[e,v] for v in middle)
            d = ranks[f]-ranks[e]
            kernel = [0]*(d+1)
            for v in middle+[f]:
                kernel[ranks[v]-ranks[e]] += (-1)**d * mu[e,v]
            assert sum(kernel)==0
            c = 0
            for i in range(d):
                c -= kernel[i]
                for a,u in enumerate(h[e]):
                    out[i+a] += c*u
        mu[f,f] = 1
        h[f] = out if f else [1]
    hs = h[E]
    assert hs == hs[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(hs[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    return len(flats),hs,g

n,k = 9,4
_,_,g0 = direct(n,k,k-1)
ts = {}
for s in (3,6,7):
    nf,h,g = direct(n,k,s)
    ts[s] = [x+F(comb(n,k-1),comb(s,k-1))*(y-x) for x,y in zip(g0,g)]
    print("individual-flat recurrence: (n,k,s), #flats, H*, Gamma, 5*T",
          (n,k,s),nf,h,g,[int(5*v) for v in ts[s]],flush=True)
    assert all((5*v).denominator==1 for v in ts[s])
A,B,C = ([int(5*v) for v in ts[s]] for s in (3,6,7))
def hull_example():
    for mass in range(3,233):
        for a in range(1,mass-1):
            for b in range(1,mass-a):
                c = mass-a-b
                p = [a*x+b*y+c*z for x,y,z in zip(A,B,C)]
                if min(p)>0 and p[1]**2 < 4*p[0]*p[2]:
                    scale = gcd(*p)
                    u,v,w = (x//scale for x in p)
                    print("convex weights for s=3,6,7 (divide by sum),",
                          "primitive gamma, discriminant, exact multiplier:",
                          (a,b,c),(u,v,w),v*v-4*u*w,F(scale,5*mass),flush=True)
                    return
    raise AssertionError("missing relaxation witness")
hull_example()

# Construct the actual designs. Points are indexed 0,...,n-1; order blocks
# lexicographically, so retaining the first b gives a specific matroid for each b.
def sublines(q):
    m = q*q
    if q==4:
        def add(a,b): return a^b
        def sub(a,b): return a^b
        def mul(a,b):
            out = 0
            while b:
                if b&1: out ^= a
                b >>= 1
                a <<= 1
                if a&16: a ^= 0b10011
            return out
    else:
        D = {5:2,7:3}[q]
        def add(a,b): return (a%q+b%q)%q+q*((a//q+b//q)%q)
        def sub(a,b): return (a%q-b%q)%q+q*((a//q-b//q)%q)
        def mul(a,b):
            v,u = divmod(a,q)
            y,x = divmod(b,q)
            return (u*x+D*v*y)%q+q*((u*y+v*x)%q)
    M = [[mul(a,b) for b in range(m)] for a in range(m)]
    inv = [None]+[M[a].index(1) for a in range(1,m)]
    def power(x,n):
        v = 1
        for _ in range(n): v = M[v][x]
        return v
    subfield = [x for x in range(m) if power(x,q)==x]
    assert len(subfield)==q
    pt = [(x,1) for x in range(m)]+[(1,0)]
    def det(A,B): return sub(M[A[0]][B[1]],M[A[1]][B[0]])
    blocks,seen = [],set()
    for ijk in combinations(range(m+1),3):
        if ijk in seen: continue
        i,j,k = ijk
        A,B,C = pt[i],pt[j],pt[k]
        a,b = det(C,B),det(A,C)
        image = [i]
        for x in subfield:
            u = add(M[M[a][x]][A[0]],M[b][B[0]])
            v = add(M[M[a][x]][A[1]],M[b][B[1]])
            image.append(M[u][inv[v]] if v else m)
        block = tuple(sorted(image))
        triples = set(combinations(block,3))
        assert len(set(block))==q+1 and ijk in triples and not (seen & triples)
        seen.update(triples)
        blocks.append(block)
    assert len(seen)==comb(m+1,3)
    return sorted(blocks)

def witt():
    g = sum(1<<j for j in (0,1,5,6,7,9,11))
    words = [0]
    for j in range(12):
        words += [u^(g<<j) for u in words]
    def support(u): return tuple(j for j in range(24) if u>>j & 1)
    extended = [u | ((u.bit_count()%2)<<23) for u in words]
    return (sorted(support(u) for u in words if u.bit_count()==7),
            sorted(support(u) for u in extended if u.bit_count()==8))

w23,w24 = witt()
for t,s,n,blocks in [(3,q+1,q*q+1,sublines(q)) for q in (4,5,7)]+[
                     (4,7,23,w23),(5,8,24,w24)]:
    incidence = Counter(T for block in blocks for T in combinations(block,t))
    assert len(incidence)==comb(n,t) and set(incidence.values())=={1}
    print("verified design (t,s,n), blocks, covered t-sets, lex-first block:",
          (t,s,n),len(blocks),len(incidence),blocks[0],flush=True)
```
