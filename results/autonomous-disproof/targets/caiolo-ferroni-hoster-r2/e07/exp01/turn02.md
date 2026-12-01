```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, gcd, prod
from time import monotonic
from sympy import ZZ, factorint
from sympy.polys.euclidtools import dup_discriminant

# Extend the same test to ALL field sizes for complete low-rank slices.
# Each gamma coefficient has q-degree <= D=binom(r,2): a rank-s
# subflat multiplicity has degree <= s(r-s), since it counts a subset
# of the Grassmannian for infinitely many q. Induct on the incidence recurrence.
start = monotonic()

def shapes(r):
    for w in range(2, 8):
        s = r-w
        for k in (2, 3):
            for u in product(range(1, s), repeat=k):
                if sum(u) == s and tuple(sorted(u)) == u and u[0] != u[-1]:
                    for h in range(w+1):
                        yield w,h,u

@cache
def K(e):
    # Gamma coefficients of 1+x+...+x^e.
    return tuple((-1)**j*comb(e-j,j) for j in range(e//2+1))

def sample(q, cases, r):
    G = [[1]]
    for n in range(1,r+1):
        G.append([1]+[G[-1][i-1]+q**i*G[-1][i] for i in range(1,n)]+[1])

    @cache
    def branches(u):
        z = Counter()
        for v in product(*(range(d+1) for d in u)):
            z[tuple(sorted(i for i in v if i))] += prod(G[d][i] for d,i in zip(u,v))
        return list(z.items())

    @cache
    def FH(c,h,u):
        n = c+sum(u)
        if not n:
            return (1,), (1,)
        by_gap = [[0]*((n-e)//2+1) for e in range(n+1)]
        for v,m in branches(u):
            s = sum(v)
            for hp in range(h+1):
                for a in range(c-h+1 if v else 1):
                    p = hp+a
                    e = n-p-s
                    if not e:
                        continue
                    mult = G[h][hp]*G[c-h][a]*q**((h-hp)*a+(c-p)*s)*m
                    if not e%2:
                        mult = -mult
                    lower = FH(p,hp,v)[0]
                    target = by_gap[e]
                    for i,b in enumerate(lower):
                        target[i] += mult*b
        F,H = [0]*(n//2+1), [0]*((n-1)//2+1)
        for e in range(1,n+1):
            for out,kernel in ((F,K(e)),(H,K(e-1))):
                for j,a in enumerate(kernel):
                    for i,b in enumerate(by_gap[e]):
                        out[i+j] += a*b
        return tuple(F),tuple(H)

    result = [FH(*case)[1] for case in cases]
    FH.cache_clear()
    branches.cache_clear()
    return result

def differences(v):
    row = list(v)
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out

def primitive(v):
    while v and v[-1] == 0:
        v.pop()
    d = gcd(*v)
    return [a//d for a in v] if d > 1 else v

def sturm(v):
    a = primitive(list(v))
    degree = len(a)-1
    b = primitive([i*a[i] for i in range(1,len(a))])
    signs = []
    while True:
        signs.append(((-1)**(len(a)-1)*a[-1], a[0], a[-1]))
        if not b:
            break
        t = a[:]
        L = abs(b[-1])
        while len(t) >= len(b):
            k = t[-1] if b[-1] > 0 else -t[-1]
            d = gcd(k,L)
            shift = len(t)-len(b)
            if L != d:
                t = [c*(L//d) for c in t]
            for i,c in enumerate(b):
                t[shift+i] -= (k//d)*c
            while t and not t[-1]:
                t.pop()
        a,b = b,primitive([-c for c in t])
    def changes(col):
        ss = [v > 0 for v in col if v]
        return sum(a != b for a,b in zip(ss,ss[1:]))
    return (degree-len(a)+1, *(changes(col) for col in zip(*signs)))

def run(r):
    cases = list(shapes(r))
    D = comb(r,2)
    m = (r-1)//2
    N = (2*m-2)*D  # discriminant is homogeneous of coefficient-degree 2m-2
    samples = [sample(q,cases,r) for q in range(2,D+4)]
    certified = 0
    shifts = Counter()
    failures = []
    for ci,case in enumerate(cases):
        state = [differences([v[ci][j] for v in samples[:-1]]) for j in range(m+1)]
        for j,row in enumerate(state):
            assert sum(a*comb(D+1,i) for i,a in enumerate(row)) == samples[-1][ci][j]
        rows = [[],[],[]]  # constant, leading coefficient, discriminant
        for q in range(2,N+19):
            g = [row[0] for row in state]
            cert = sturm(g)
            if cert != (m,m,0,0):
                print("exception: rank,q,(w,h,u),Gamma,Sturm,field?",r,q,case,g,cert,
                      len(factorint(q)) == 1,flush=True)
                if len(factorint(q)) == 1:
                    n = r-1
                    H = [sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)
                             if j <= i <= n-j) for i in range(n+1)]
                    print("H ascending; (square-free degree,V-,V0,V+)",H,sturm(H),flush=True)
                return False
            rows[0].append(g[0])
            rows[1].append(g[-1])
            rows[2].append(int(dup_discriminant([ZZ(a) for a in reversed(g)],ZZ)))
            for row in state:
                for i in range(len(row)-1):
                    row[i] += row[i+1]

        for q0 in (2,3,4,8,16):
            ok = True
            for values,degree in zip(rows,(D,D,N)):
                i = q0-2
                d = differences(values[i:i+degree+1])
                assert sum(a*comb(degree+1,j) for j,a in enumerate(d)) == values[i+degree+1]
                if d[0] <= 0 or min(d) < 0:
                    ok = False
                    break
            if ok:
                # The Newton expansion in binom(q-q0,j) is strictly
                # positive on the whole real tail q >= q0+N. There the
                # degree cannot drop, roots cannot collide or cross 0,
                # and the starting Sturm count persists. Smaller integer
                # q, including every smaller prime power, were tested above.
                certified += 1
                shifts[q0] += 1
                break
        else:
            failures.append(case)

        if monotonic()-start > 260:
            print("time bound: rank, cases finished, all-q certified, shifts, unresolved",
                  r,ci+1,certified,dict(shifts),failures[:8],flush=True)
            return False
    print("rank,dimension triples,Sturm q range,all-q certified,Newton origins,unresolved",
          r,len(cases),(2,N+18),certified,dict(shifts),failures[:8],
          "seconds",round(monotonic()-start,1),flush=True)
    return True

for rank in (9,10,11):
    if not run(rank):
        break
```
