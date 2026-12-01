```python
from math import comb
from fractions import Fraction
from functools import cache

# A lower interval is represented by its augmented polynomial F*, coefficients low first.
def assemble(rank, lower):
    F = [0] * (rank + 1)
    H = [0] * (rank + 1)
    for count, f in lower:
        gap = rank - (len(f) - 1)
        assert gap > 0
        sign = (-1)**(gap + 1)
        for i, a in enumerate(f):
            v = sign * count * a
            for j in range(gap + 1):
                F[i+j] += v
            H[i+gap] -= v
    H = [a+b for a,b in zip(H,F)]
    assert H[-1] == 0 and H[:-1] == H[-2::-1] and F == F[::-1]
    return tuple(F), tuple(H[:-1])

@cache
def boolean(j):
    if j == 0:
        return (1,)
    return assemble(j, [(comb(j,i), boolean(i)) for i in range(j)])[0]

@cache
def tipped(j, p):
    # Tip and j full legs with independent projected directions.
    lower = [(comb(j,i)*p**i, boolean(i)) for i in range(j+1)]
    lower += [(comb(j,i), tipped(i,p)) for i in range(j)]
    return assemble(j+1, lower)[0]

@cache
def circuit(r):
    # Lower interval of a balanced transversal: U_{r-1,r}.
    return assemble(r-1, [(comb(r,i), boolean(i)) for i in range(r-1)])[0]

def gamma(h):
    n = len(h)-1
    rem = list(h)
    g = []
    for k in range(n//2+1):
        a = rem[k]
        g.append(a)
        for i in range(n-2*k+1):
            rem[k+i] -= a*comb(n-2*k,i)
    assert not any(rem)
    return tuple(g)

@cache
def euler(r):
    if r == 1:
        return (1,)
    prev = (0,) + euler(r-1) + (0,)
    return tuple((k+1)*prev[k+1] + (r-k)*prev[k] for k in range(r))

@cache
def endpoints(r,p):
    lower = [(comb(r,j)*p**j, boolean(j)) for j in range(r-1)]
    lower += [(comb(r,j), tipped(j,p)) for j in range(r-1)]
    N = p**(r-1)
    h0 = assemble(r, lower + [(N,circuit(r))])[1]
    hN = assemble(r, lower + [(r*N,boolean(r-1))])[1]
    assert all(v-u == N*a for u,v,a in zip(h0,hN,euler(r)))
    return gamma(h0), gamma(hN)

def newton_rows(vals):
    rows = []
    while vals:
        rows.append(vals[0])
        vals = [tuple(b-a for a,b in zip(u,v)) for u,v in zip(vals,vals[1:])]
    return rows

def hom(g,t):
    v, qk = g[-1], 1
    for a in reversed(g[:-1]):
        qk *= t.denominator
        v = t.numerator*v + qk*a
    return v

def cuts(polys):
    d = len(polys[0])-1
    if not all(g[0] > 0 and g[-1] > 0 for g in polys):
        return None
    for subdiv in (1,4,32,256):
        out = []
        for e in range(-32,16):
            for m in range(subdiv,2*subdiv):
                t = -Fraction(2)**e * Fraction(m,subdiv)
                s = (-1)**(len(out)+1)
                if all(s*hom(g,t)>0 for g in polys):
                    out.append(t)
                    if len(out)==d-1:
                        return out
    return None

def show(c):
    return None if c is None else tuple(str(t) for t in c)

total = 0
for r in range(7,14):
    sample = [g for p in (2,3,5) for g in endpoints(r,p)]
    total += sum(p**(r-1)+1 for p in (2,3,5))
    c = cuts(sample)
    print("r",r,"shared endpoint cuts",show(c))
    if c is None:
        print("  per p",[(p,show(cuts(endpoints(r,p)))) for p in (2,3,5)])

    # Both endpoints have degree <= r-1 in p: tipped(j,p) has degree <= j
    # by its recursion. Forward differences give coefficients of binom(p-2,k).
    rows = [newton_rows([endpoints(r,p)[i] for p in range(2,r+2)]) for i in (0,1)]
    for p in (r+2,2*r+1):
        for i in (0,1):
            assert endpoints(r,p)[i] == tuple(
                sum(comb(p-2,k)*row[j] for k,row in enumerate(rows[i]))
                for j in range(len(rows[i][0])))
    for label, pol in (("both endpoints, all p",rows[0]+rows[1]),
                       ("base plus Eulerian direction, all p",rows[0]+[gamma(euler(r))])):
        cert = cuts(pol)
        print(" ",label,show(cert))
        if cert is not None:
            minima = [min(g[0] for g in pol)]
            minima += [min((-1)**i*hom(g,t) for g in pol) for i,t in enumerate(cert,1)]
            minima += [min(g[-1] for g in pol)]
            print("   signed integer minima",minima)
    if r == 7:
        print("  binary endpoints",endpoints(7,2),"increment",gamma(euler(7)))
print("requested integer (r,p,b) triples",total)
```
