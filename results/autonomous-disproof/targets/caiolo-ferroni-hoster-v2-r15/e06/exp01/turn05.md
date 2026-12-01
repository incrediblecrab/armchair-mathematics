```python
from array import array
from collections import Counter
from math import comb
from time import monotonic
import sympy as sp

# Independent check: enumerate spans of the actual columns. No fiber types,
# Gaussian binomials, offset classification, or gamma formula in the inversion.
start = monotonic()
r = 9
off = (0, 0, 1, 0, 2, 0, 0)
cols = sorted([v | (b << 4) for v,b in enumerate(off,1)] +
              [8 | (k << 4) for k in range(32)])
assert len(set(cols)) == 39
ground = sum(1 << v for v in cols)
ambient = 1 << r
low = [sum(1 << u for u in range(ambient) if not (u & (1 << i))) for i in range(r)]
shifts = {v: [(1 << i,low[i]) for i in range(r) if v & (1 << i)] for v in cols}

def translate(W,v):
    for d,mask in shifts[v]:
        W = ((W & mask) << d) | ((W >> d) & mask)
    return W

def lattice():
    states = [1]  # bit 0 is the zero vector
    index = {1:0}
    layers = [(0,1)]
    edges = {v:(array("I"),array("I")) for v in cols}
    for _ in range(r):
        first,last = layers[-1]
        for s in range(first,last):
            W = states[s]
            left = ground & ~W
            while left:
                v = (left & -left).bit_length()-1
                U = W | translate(W,v)
                t = index.get(U)
                if t is None:
                    t = len(states)
                    index[U] = t
                    states.append(U)
                assert t >= last
                src,dst = edges[v]
                src.append(s)
                dst.append(t)
                left &= ~U
        layers.append((last,len(states)))
    assert layers[-1][1]-layers[-1][0] == 1
    assert states[-1] == (1 << ambient)-1
    return layers,[edges[v] for v in cols]

layers,edges = lattice()
N = layers[-1][1]
print("explicit columns",cols,flush=True)
print("flats by rank",[b-a for a,b in layers],"covers",sum(len(s) for s,t in edges),
      "elapsed",round(monotonic()-start,2),flush=True)

# At x=z, sigma=(chi^rev)^sgn=V^{-1} Z, V_st=(-z)^gap, Z_st=(-1)^gap.
# The unique increasing maximal chain in each interval gives a zeta transform
# by cover-label sweeps. Reverse the sweep and negate its weight for the inverse.
# H bar(sigma)=-I, so (z-1)H_0t=sum_{s<t} H_0s sigma_st, for t>0.
def direct(z):
    accum = [0]*N
    H = [0]*N
    H[0] = 1
    for i,(lo,hi) in enumerate(layers):
        if i:
            for t in range(lo,hi):
                H[t],rem = divmod(accum[t],z-1)
                assert rem == 0
        if i==r:
            return H[lo]
        u = [0]*N
        u[lo:hi] = H[lo:hi]
        for src,dst in reversed(edges):
            for s,t in zip(src,dst):
                if u[s]:
                    u[t] += z*u[s]
        for src,dst in edges:
            for s,t in zip(src,dst):
                if u[s]:
                    u[t] -= u[s]
        for t in range(hi,N):
            accum[t] += u[t]

# Interpolate H itself at nine distinct integers, using only deg H <= r-1.
def at(z):
    h = direct(z)
    print("H evaluation",z,h,"elapsed",round(monotonic()-start,2),flush=True)
    return z,h

x = sp.Symbol("x")
pairs = [at(z) for z in range(-4,6) if z != 1]
H = sp.Poly(sp.interpolate(pairs,x),x,domain=sp.ZZ)
P = [int(H.nth(i)) for i in range(r)]
assert P == P[::-1]
G = []
for i in range((r+1)//2):
    G.append(P[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(G)))
assert tuple(G)==(200424,17962755,166603603,250584321,33757532)
S = H.sqf_part().sturm()
def var(vals):
    v = [sp.sign(a) for a in vals if a]
    return sum(a!=b for a,b in zip(v,v[1:]))
print("H ascending",P,"G ascending",G)
print("H squarefree degree",H.sqf_part().degree(),"Sturm variations (-inf,0,+inf)",
      (var([f.LC()*(-1)**f.degree() for f in S]),var([f.nth(0) for f in S]),
       var([f.LC() for f in S])))
print("H rational isolators",H.intervals(eps=sp.Rational(1,32)))
```
