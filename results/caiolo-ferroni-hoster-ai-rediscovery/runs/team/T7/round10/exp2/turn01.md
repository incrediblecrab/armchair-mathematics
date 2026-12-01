```python
from itertools import product, combinations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

P = tuple(product(range(3), repeat=2))
GL = [g for g in product(range(3), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 3]
I, swap = (1,0,0,1), (0,1,1,0)
def image(S, g, v=(0,0)):
    a,b,c,d = g
    return tuple(sorted(((a*x+b*y+v[0]) % 3, (c*x+d*y+v[1]) % 3) for x,y in S))

seed = tuple(sorted(((0,0),(1,0),(2,0),(0,1),(1,1))))
remaining = set(combinations(P,5))
reps = []
while remaining:
    A = seed if not reps else min(remaining)
    orb = {image(A,g,v) for g in GL for v in P}
    assert orb <= remaining
    remaining -= orb
    reps.append(A)
    print("affine class", len(reps)-1, A, "orbit size", len(orb), flush=True)

n, r = 14, 10
size = 1 << n
masks = np.arange(size)
pop = np.array([s.bit_count() for s in range(size)], dtype=np.int16)
normals = [v for v in product(range(3), repeat=4) if next((a for a in v if a), 0)==1]
line = [(1,0,0,0),(0,1,0,0),(1,1,0,0),(1,2,0,0)]
def ranks(A, B):
    cols = line + [p+(1,0) for p in A] + [p+(0,1) for p in B]
    orth = [(1 << len(normals))-1]
    planes = [0]*len(normals)
    for i, v in enumerate(cols):
        annih = 0
        for j,h in enumerate(normals):
            if sum(a*b for a,b in zip(v,h)) % 3 == 0:
                annih |= 1 << j
                planes[j] |= 1 << i
        orth += [m & annih for m in orth]
    dim = {40:0, 13:1, 4:2, 1:3, 0:4}
    primal = np.fromiter((dim[m.bit_count()] for m in orth), dtype=np.int16, count=size)
    rank = pop - 4 + primal[::-1]
    assert rank[0]==0 and rank[-1]==r
    flat = np.ones(size,dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((masks & bit)!=0) | (rank[masks | bit] > rank)
    levels = [masks[flat & (rank==i)] for i in range(r+1)]
    assert levels[0].tolist()==[0] and levels[-1].tolist()==[size-1]
    hist = Counter(m.bit_count() for m in set(planes) if primal[m]==3)
    mu = sum((-1)**int(s) for s in pop[rank==r])
    return levels, hist, mu

def chow(A,B):
    levels, planes, mu = ranks(A,B)
    F = np.zeros((size,r+1),dtype=np.int64)
    F[0,0] = 1
    for i,L in enumerate(levels[:-1]):
        k = i+1
        Z = np.zeros((size,k),dtype=np.int64)
        Z[L] = F[L,:k]
        bound = int(np.abs(Z[L]).max()) * len(L)
        assert int(np.abs(F).max()) + k*bound < 2**62
        for u in range(n):
            h = 1 << u
            z = Z.reshape(-1,2*h,k)
            z[:,h:] += z[:,:h]
        for j in range(i+1,r+1):
            T = levels[j]
            d = j-i
            part = Z[T] if d%2 else -Z[T]
            for t in range(d+1):
                F[T,t:t+k] += part
    # Both versions of Proposition 4.7; sums here use arbitrary-precision integers.
    H = [0]*(r+1)
    xH = [0]*(r+1)
    for i,L in enumerate(levels):
        d = r-i
        for k in range(i+1):
            a = (-1)**d * sum(map(int,F[L,k]))
            H[d+k] += a
            xH[k] += a
    assert H[-1]==0 and xH==[0]+H[:-1]
    H = tuple(H[:-1])
    assert H==H[::-1] and H[0]==(-1)**r*mu
    G = []
    for j in range(5):
        G.append(H[j]-sum(a*comb(9-2*k,j-k) for k,a in enumerate(G)))
    return tuple(G), H, tuple(map(len,levels)), dict(sorted(planes.items()))

for g in (I,swap):
    print("seed",g,"G,H,flat counts,primal plane sizes",chow(seed,image(seed,g)),flush=True)

tables = {}
for i,A in enumerate(reps):
    for j,B in enumerate(reps):
        counts = Counter()
        for g in GL:
            G,H,_,_ = chow(A,image(B,g))
            counts[G] += 1
        tables[i,j] = counts
        print("ordered pair",i,j,"twists",sum(counts.values()),"distinct",len(counts),flush=True)

Gs = sorted(set().union(*(set(c) for c in tables.values())))
for k,G in enumerate(Gs):
    print("G",k,G,"multiplicities in pair order",[c[G] for c in tables.values()])

t = sp.symbols("t")
def variations(signs):
    u = [s for s in signs if s]
    return sum(a!=b for a,b in zip(u,u[1:]))
def sign(a):
    return int(sp.sign(a))

sturm = Counter()
bands = []
for k,G in enumerate(Gs):
    p = sp.Poly.from_list(list(G[::-1]),t)
    q = p.sqf_part()
    st = q.sturm()
    v = variations([sign(f.LC())*(-1)**f.degree() for f in st])
    w = variations([sign(f.eval(0)) for f in st])
    sturm[(p.degree(),q.degree(),v,w)] += 1
    if v-w != q.degree() or min(G)<=0:
        print("inspect",k,"Sturm",v,w,"isolations",p.intervals())
    if p.degree()==4 and v-w==4:
        roots = sp.Poly(p.as_expr().subs(t,-t),t).intervals(eps=sp.Rational(1,10**8))
        bands.append([(Fraction(a),Fraction(b)) for ((a,b),m) in roots])
print("Sturm (degree,square-free degree,V(-infinity),V(0))",dict(sturm))
if len(bands)==len(Gs):
    print("min constant and leading",min(G[0] for G in Gs),min(G[-1] for G in Gs))
    for j in range(1,4):
        lo = max(b[j-1][1] for b in bands)
        hi = min(b[j][0] for b in bands)
        if lo>=hi:
            print("no common gap certified",j,lo,hi)
            continue
        den = 1
        while Fraction(int(lo*den)+1,den)>=hi:
            den += 1
        a,b = int(lo*den)+1,den
        values = [(-1)**j*sum(c*(-a)**k*b**(4-k) for k,c in enumerate(G)) for G in Gs]
        assert min(values)>0
        print("cut",j,Fraction(-a,b),"minimum signed b^4 evaluation",min(values))
```
