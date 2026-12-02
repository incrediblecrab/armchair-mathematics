```python
from itertools import accumulate
from math import comb
from fractions import Fraction
from sympy import Poly, Rational, symbols, primerange

# Look for a common set of separating points of the two ENDPOINT
# gamma polynomials. By affinity in k these certify every intermediate k.
# Scale the root coordinate as z=-q*t to keep the large-q gaps visible.
R, BASE, CAP = 24, 512, 4096
rs = range(13, R+1)
X = symbols("t")

def endpoints(q):
    Q = [[1]]
    for n in range(1,R+1):
        a = Q[-1]
        Q.append([1]+[a[i-1]+q**i*a[i] for i in range(1,n)]+[1])
    qp = [q**i for i in range(2*R+1)]
    out = {}
    for keep in (False,True):
        for k in (2,q+1):
            F = {(0,0): [1]}
            for d in range(1,R+1):
                for j in range(0 if keep else 1,min(d,2)+1):
                    if d-j > R-2:
                        continue
                    fd, hx = [0]*(d+2), [0]*(d+1)
                    need = j == 2 and d in rs
                    for (e,l),v in F.items():
                        if e >= d or j < l or d-j < e-l:
                            continue
                        gap = d-e
                        n = (k if (j,l)==(2,1) else Q[j][l])*Q[d-j][e-l]
                        n *= qp[l*(d-j-e+l)]
                        if gap % 2:
                            n = -n
                        for i,c in enumerate(v):
                            w = n*c
                            fd[i] -= w
                            fd[i+gap+1] += w
                            if need:
                                hx[i+gap] += w
                    f = list(accumulate(fd[:-1]))
                    F[d,j] = f
                    if need:
                        h = [a+b for a,b in zip(f,hx)]
                        assert h[-1]==0 and h[:-1]==h[-2::-1]
                        g = []
                        for i in range((d-1)//2+1):
                            g.append(h[i]-sum(g[t]*comb(d-1-2*t,i-t)
                                              for t in range(i)))
                        out.setdefault((keep,d),[]).append(g)
    return out

def fr(t):
    return Fraction(int(t.p),int(t.q))

def separators(pair,q):
    intervals = []
    m = len(pair[0])-1
    for g in pair:
        p = Poly.from_list([c*(-q)**i for i,c in enumerate(g)][::-1],X)
        isol = p.intervals(eps=Rational(1,2**36))
        assert len(isol)==m and all(h==1 and a>=0 for (a,b),h in isol), (q,g)
        intervals.append([(fr(a),fr(b)) for (a,b),h in isol])
    nodes = []
    for i in range(m-1):
        lo = max(I[i][1] for I in intervals)
        hi = min(I[i+1][0] for I in intervals)
        if lo >= hi:
            return None
        den = 1
        while (hi-lo)*den < 8:
            den *= 2
        t = Fraction(((lo+hi)*den)//2,den)
        nodes.append((t.numerator,t.denominator))
    return nodes

def signs(g,q,nodes):
    yield g[0]
    for j,(num,den) in enumerate(nodes,1):
        a, b, bp = -q*num, g[-1], den
        for c in g[-2::-1]:
            b = b*a + bp*c
            bp *= den
        yield (-1)**j*b
    yield g[-1]

def ok(pair,q,nodes):
    return nodes is not None and all(v>0 for g in pair for v in signs(g,q,nodes))

def newton(v):
    c = []
    while v:
        c.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    while c and c[-1]==0:
        c.pop()
    return c

def cert_start(c):
    # At BASE+h, Delta^j f = sum_l binom(h,l) Delta^(j+l) f(BASE).
    assert c and c[-1]>0
    bad = [i for i,v in enumerate(c) if v<0 or (i==0 and v==0)]
    if not bad:
        return BASE
    h = 1
    while True:
        bc = [comb(h,i) for i in range(min(len(c)-1,h)+1)]
        if all(sum(b*v for b,v in zip(bc,c[j:])) > 0
               for j in range(max(bad)+1)):
            return BASE+h
        h *= 2

qref = 2**20
ref = endpoints(qref)
nodes = {key:separators(pair,qref) for key,pair in ref.items()}
assert all(ok(pair,qref,nodes[key]) for key,pair in ref.items())

# Every flag count is polynomial in q of degree <= binom(r,2)
# for BOTH endpoints. The additional q^i from z=-q*t costs at most m.
def degree(r):
    return comb(r,2)+(r-1)//2

cols = {}
for q in range(BASE,BASE+degree(R)+3):
    for key,pair in endpoints(q).items():
        if q > BASE+degree(key[1])+2:
            continue
        for end,g in enumerate(pair):
            for i,v in enumerate(signs(g,q,nodes[key])):
                cols.setdefault((key,end,i),[]).append(v)
starts = {key:BASE for key in ref}
for (key,end,i),v in cols.items():
    c = newton(v)
    assert len(c)-1 <= degree(key[1])
    starts[key] = max(starts[key],cert_start(c))
del cols
for r in rs:
    print("r, certified all q >= (removed, retained):",
          r,starts[False,r],starts[True,r],flush=True)

active = dict(nodes)
refresh = dict.fromkeys(ref,0)
tested = dict.fromkeys(ref,0)
fallback = []
for q in primerange(2,min(CAP+1,max(starts.values()))):
    data = endpoints(q)
    for key,pair in data.items():
        if q >= starts[key]:
            continue
        if not ok(pair,q,active[key]):
            active[key] = separators(pair,q)
            refresh[key] += 1
        if not ok(pair,q,active[key]):
            # A lack of a common separator is not by itself a failure.
            fallback.append((key,q))
            for k in range(2,q+2):
                g = [a+(k-2)*((b-a)//(q-1)) for a,b in zip(*pair)]
                p = Poly.from_list(g[::-1],X).sqf_part()
                n = p.count_roots(-float("inf"),0)
                if n != p.degree():
                    print("CANDIDATE:",key,q,k,g,p.degree(),n,flush=True)
                    raise SystemExit
        tested[key] += 1
for r in rs:
    print("r, finite primes certified (removed,retained), template refreshes:",
          r,tested[False,r],tested[True,r],refresh[False,r],refresh[True,r])
print("finite cap, individual-k fallbacks:",CAP,fallback)
```
