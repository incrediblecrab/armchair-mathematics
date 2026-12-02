```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial
import sympy as sp

# A connected component is an interval graph. Encode [l,r] by 16*l+r.
# Its quotient by connected blocks is represented by their interval unions.
@lru_cache(None)
def component(I):
    assert I
    cols = []
    for c in range(I[0] >> 4, max(z & 15 for z in I) + 1):
        col = sum(1 << i for i,z in enumerate(I) if z >> 4 <= c <= (z & 15))
        if not cols or cols[-1] != col:
            cols.append(col)
    maximal = [v for i,v in enumerate(cols)
               if not (i and v & cols[i-1] == v)
               and not (i+1 < len(cols) and v & cols[i+1] == v)]
    forward, backward = [], []
    end = len(maximal)-1
    for i in range(len(I)):
        where = [j for j,v in enumerate(maximal) if v & (1 << i)]
        l,r = where[0],where[-1]
        forward.append(16*l+r)
        backward.append(16*(end-r)+end-l)
    return min(tuple(sorted(forward)),tuple(sorted(backward)))

def finish(closed, live):
    return tuple(sorted(closed + (component(live),))) if live else closed

@lru_cache(None)
def flats_one(I):
    # At every prefix, a nonzero block must be connected: intervals arrive
    # by left endpoint, so the earlier neighbors of the last vertex are a clique.
    states = {((),(),0):1}
    for v in I:
        l,r = v >> 4,v & 15
        nxt = defaultdict(int)
        for (closed, live, power), w in states.items():
            if live and all((z & 15) < l for z in live):
                closed,live = finish(closed,live),()
            nxt[closed, live, power] += w                  # zero
            nxt[closed, tuple(sorted(live+(v,))), power] += w  # singleton
            i = 0
            while i < len(live):
                z = live[i]
                j = i+1
                while j < len(live) and live[j] == z:
                    j += 1
                if (z & 15) >= l:
                    new = ((z >> 4) << 4) + max(z & 15,r)
                    extended = live if new == z else tuple(sorted(live[:i]+(new,)+live[i+1:]))
                    nxt[closed, extended, power+1] += (j-i)*w
                i = j
        states = nxt
    out = Counter()
    for (closed,live,p),w in states.items():
        out[finish(closed,live),p] += w
    assert out[((I,),0)] == 1 and out[((),0)] == 1
    return out

@lru_cache(None)
def flats(G):
    if not G:
        return {((),0):1}
    if len(G) == 1:
        return flats_one(G[0])
    out = Counter()
    for (A,p),c in flats(G[:-1]).items():
        for (B,q),b in flats_one(G[-1]).items():
            out[tuple(sorted(A+B)), p+q] += c*b
    return out

# Exact Kronecker packing. The sum of absolute contributions to H(x,m)
# is bounded by the number of chains at m=1 times 2^n, since d+1 <= 2^d.
# There are <= 78^12 maximal chains (atom-label sequences), each with
# <= 2^12 subchains starting at the bottom. Thus 128 bits per digit suffice.
W = 128
X = 1 << W
Mshift = 13*W
def size(G):
    return sum(map(len,G))
@lru_cache(None)
def term(n,G):
    d = n-size(G)
    return (-1)**(d+1)*((X**(d+1)-1)//(X-1))*H(G)
@lru_cache(None)
def H(G):
    n = size(G)
    if not n:
        return 1
    return (-X)**n + sum((c * term(n,Q)) << (Mshift*p)
                         for (Q,p),c in flats(G).items() if Q != G)

def unpack(z,bits,length):
    base = 1 << bits
    mask,half = base-1,base>>1
    out = []
    for _ in range(length):
        digit = ((z+half)&mask)-half
        out.append(digit)
        z = (z-digit) >> bits
    assert z == 0
    return out

def gamma(G):
    n = size(G)
    digits = unpack(H(G),W,13*(n+1))
    h = [digits[i::13] for i in range(13)]
    assert not any(any(row) for row in h[n:]) and h[:n] == h[:n][::-1]
    # Independent constant-term check using the chordal chromatic factors.
    const = [1]
    for I in G:
        for i,z in enumerate(I):
            b = sum((v & 15) >= z >> 4 for v in I[:i])
            const = [a+b*c for a,c in zip(const+[0],[0]+const)]
    assert h[0] == const
    g = []
    for j in range((n-1)//2+1):
        row = h[j][:]
        for k,r in enumerate(g):
            b = comb(n-1-2*k,j-k)
            row = [a-b*c for a,c in zip(row,r)]
        assert row[-1] == 0
        g.append(row[:-1])
    return [[sum(comb(i,j)*row[i] for i in range(j,n)) for j in range(n)] for row in g]

T,U = sp.symbols("t u")
def ev(row,u):
    v = 0
    for c in reversed(row):
        v = v*u+c
    return v

def discriminant(g):
    s,n = len(g)-1,len(g[0])
    L = max(sum(map(abs,row)) for row in g)
    # The universal discriminant's coefficient 1-norm is bounded using
    # the Sylvester determinant, then dropping its formal leading factor.
    bound = factorial(2*s-1)*s**s*L**(2*s-2)
    bits = bound.bit_length()+2
    arg = 1 << bits
    vals = [ev(row,arg) for row in g]
    assert vals[-1]
    p = sp.Poly.from_list(vals[::-1],T,domain=sp.ZZ)
    delta = unpack(int(p.discriminant()),bits,(2*s-2)*(n-1)+1)
    while delta and not delta[-1]:
        delta.pop()
    assert delta
    return delta

def cuts(row):
    if row[0] and (all(z >= 0 for z in row) or all(z <= 0 for z in row)):
        return []
    p = sp.Poly.from_list(row[::-1],U,domain=sp.ZZ)
    return [ab for ab,mult in p.intervals(inf=0,eps=sp.Rational(1,4))]

def sturm(vals):
    p = sp.Poly.from_list(vals[::-1],T,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def V(values):
        signs = [z>0 for z in values if z]
        return sum(int(a != b) for a,b in zip(signs,signs[1:]))
    return p.degree(),(V([q.LC()*(-1)**q.degree() for q in seq]),
                       V([q.eval(0) for q in seq]),V([q.LC() for q in seq]))

roots = defaultdict(set)
for n in range(8,13):
    for s in (1,2):
        for a in range(s,n+1):
            b = n+s-a
            if b >= a:
                I = (0,)*(a-s)+(1,)*s+(17,)*(b-s)
                roots[(component(I),)].add(("overlap",s,a,b))
    for a in range(1,n):
        for b in range(a,n):
            length = n+1-a-b
            if length >= 1:
                I = ((0,)*(a-1)+tuple(16*i+i+1 for i in range(length+1))
                     +(17*(length+1),)*(b-1))
                roots[(component(I),)].add(("path",length,a,b))

probes = sorted({Fraction(a,b) for a in (1,2,3,4,5,6,7,8,12,16,24,32,48,64)
                 for b in (1,2,3,4,5,6,7,8,9,10,12,14,16,20,24,32,40,48,64,96,128,256,512,1024)})
for n in range(8,13):
    batch = [G for G in roots if size(G)==n]
    counts,st = Counter(), Counter()
    signed = {e:set(probes) for e in (-1,1)}
    degrees = []
    for G in batch:
        g = gamma(G)
        s = len(g)-1
        delta = discriminant(g)
        degrees.append(len(delta)-1)
        for name,_,a,b in roots[G]:
            counts[(name, "parameter tuples")] += 1
        counts["strictly positive shifted disc coefficients, ignoring zero"] += int(delta[0]>0 and min(delta)>=0)
        bounds = cuts(delta) + cuts(g[-1])
        counts["parameter cuts"] += len(bounds)
        reps = {0}
        for lo,hi in bounds:
            reps.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
        for u in reps:
            vals = [ev(row,u) for row in g]
            sd,v = sturm(vals)
            st[(sd,v)] += 1
            if vals[0] <= 0 or v[0]-v[1] != sd:
                print("CANDIDATE",sorted(roots[G]),"m",1+u,"gamma",vals,"Sturm",sd,v,flush=True)
        for sign in (-1,1):
            for f in list(signed[sign]):
                p,q = f.numerator,f.denominator
                weights = [sign*(-p)**j*q**(s-j) for j in range(s+1)]
                coeff = [sum(a*b for a,b in zip(weights,col)) for col in zip(*g)]
                if coeff[0] <= 0 or min(coeff)<0:
                    signed[sign].remove(f)
        if ("path",2,4,7) in roots[G]:
            vals = [ev(row,1) for row in g]
            print("K4 and K7 joined by length 2, m=2: gamma ascending",vals,
                  "gamma discriminant",ev(delta,1),"Sturm",sturm(vals),flush=True)
    # Select simple common alternating separators, in order away from zero.
    choices = [(Fraction(0),0,())]
    for j in range(1,s):
        nxt = []
        for f in sorted(signed[(-1)**j]):
            old = [(cost,seq) for z,cost,seq in choices if z<f]
            if old:
                cost,seq = min(old)
                nxt.append((f,cost+f.numerator+f.denominator,seq+(-f,)))
        choices = nxt
    best = min(((cost,seq) for _,cost,seq in choices),default=(0,None))[1]
    print("n",n,"unique",len(batch),"counts",dict(counts),"disc degree",min(degrees),max(degrees),
          "Sturm",dict(st),"common separators from 0",list(map(str,best)) if best else None,flush=True)
print("packed upper-interval graph types",H.cache_info().currsize,flush=True)
```
