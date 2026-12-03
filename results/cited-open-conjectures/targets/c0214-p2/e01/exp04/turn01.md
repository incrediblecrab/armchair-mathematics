```python
from math import comb, factorial, lcm
from fractions import Fraction
from functools import cache
from itertools import combinations, product

def paths(L, notches):
    r, s = len(L), len(notches[0])
    q = r - s
    assert q > 0 and q % 2 == 0
    degrees = {M: sum(L) - sum(M) for M in notches}
    out = {M: [] for M in notches}
    pref = [0] * r
    A = [[0] * r for _ in L]
    full = (1 << r) - 1
    J = list(combinations(range(r), s))
    masks = [full ^ sum(1 << j for j in js) for js in J]
    signs = [(-1)**(sum(js) - s*(s-1)//2) for js in J]
    fixed = {(i, x) for M in notches for i, x in enumerate(M)}

    for k in range(max(degrees.values()) + q):
        # The k heights already incorporated are in descending height order
        # as their distance from the highest possible source increases.
        t = k - (q - 1)
        if t >= 0:
            @cache
            def pf(mask):
                if not mask:
                    return 1
                lo = mask & -mask
                i = lo.bit_length() - 1
                rem = avail = mask ^ lo
                total, sign = 0, 1
                while avail:
                    b = avail & -avail
                    z = A[i][b.bit_length()-1]
                    if z:
                        total += sign * z * pf(rem ^ b)
                    sign = -sign
                    avail ^= b
                return total

            minors = [sg * pf(h) for sg, h in zip(signs, masks)]
            pf.cache_clear()
            F = {}
            for i, x in fixed:
                row = []
                for j, y in enumerate(L):
                    dx, dy = y-x, t+j-i-1
                    row.append(comb(dx+dy, dx) if min(dx,dy) >= 0 else 0)
                F[i,x] = row
            for M in notches:
                if t > degrees[M]:
                    continue
                f = F[0,M[0]]
                if s == 1:
                    n = sum(v*w for v,w in zip(f,minors))
                else:
                    g = F[1,M[1]]
                    n = sum(w*(f[u]*g[v]-f[v]*g[u])
                            for (u,v),w in zip(J,minors))
                out[M].append(n)

        row = [comb(dx+dy, dx) if dy >= 0 else 0
               for j,y in enumerate(L) for dx,dy in [(y-1,k+j+1-r)]]
        for i in range(r):
            for j in range(i+1,r):
                A[i][j] += row[i]*pref[j] - pref[i]*row[j]
        pref = [u+v for u,v in zip(pref,row)]
    return out

def ideal_counts(L, M):
    cells = [(i,j) for i,y in enumerate(L)
             for j in range(i+(M[i] if i<len(M) else 0), i+y)]
    pred = [sum(1<<k for k,(a,b) in enumerate(cells)
                if (a==i and b<j) or (a<i and b==j)) for i,j in cells]
    ideals = [0]
    edges = []
    for k,p in enumerate(pred):
        bit = 1<<k
        e = [(m,m|bit) for m in ideals if (m&p)==p]
        ideals.extend(n for m,n in e)
        edges.append(e)
    ways = dict.fromkeys(ideals,0)
    ways[0] = 1
    allcells = (1<<len(cells))-1
    counts = [ways[allcells]]
    for t in range(1,len(cells)+1):
        for e in edges:
            for m,n in e:
                ways[n] += ways[m]
        counts.append(ways[allcells])
    return counts

@cache
def weights(n):
    den = lcm(*range(1,n+1))
    return den, [(-1)**(i-1)*comb(n,i)*(den//i) for i in range(1,n+1)]

def linear(V):
    assert V[:2] == [0,1]
    den,w = weights(len(V)-1)
    return Fraction(sum(x*y for x,y in zip(w,V[1:])), den)

def all_scaled(V):
    n = len(V)-1
    diff = V[:]
    D = []
    while diff:
        D.append(diff[0])
        diff = [b-a for a,b in zip(diff,diff[1:])]
    p, multiplier = [D[-1]], 1
    for k in range(n-1,-1,-1):
        multiplier *= k+1
        p = ([D[k]*multiplier-k*p[0]] +
             [p[j-1]-k*p[j] for j in range(1,len(p))] + [p[-1]])
    return p

stats = {}
def test(group,L,Ms):
    Ms = sorted(set(Ms))
    V = paths(L,Ms)
    ans = {}
    st = stats.setdefault(group,[0,0,None,0])
    for M,values in V.items():
        n = len(values)-1
        z = ans[M] = linear(values)
        st[0] += 1
        st[3] = max(st[3],n)
        if st[2] is None or z < st[2][0]:
            st[2] = (z,L,M)
        if z < 0:
            print("NEGATIVE",L,M,"degree",1,"coefficient",z,flush=True)
            raise SystemExit
        if n <= 80:
            p = all_scaled(values)
            assert p[1] == z*factorial(n)
            st[1] += 1
            for j,v in enumerate(p):
                if v < 0:
                    print("NEGATIVE",L,M,"degree",j,
                          "coefficient",Fraction(v,factorial(n)),flush=True)
                    raise SystemExit
    return ans

for L,M in [((8,6,4,2),(3,1)), ((5,4,3,2,1),(4,)),
            ((9,8,6,4,2),(2,))]:
    V = paths(L,[M])[M]
    assert V == ideal_counts(L,M)
    print("definition check",L,M,"P(0..3)",V[:4],"linear",linear(V))

for r,amax in [(4,18),(6,12),(8,8),(10,5)]:
    group = "two-notch r="+str(r)
    for a in range(2,amax+1):
        L = tuple(a*i for i in range(r,0,-1))
        b0,b1 = L[3]+1,L[2]
        c0,c1 = (L[4] if r>4 else 0)+1,L[3]
        corners = list(product((b0,b1),(c0,c1)))
        Ms = (list(product(range(b0,b1+1),range(c0,c1+1))) if a<=5
              else corners+[((b0+b1)//2,(c0+c1)//2)])
        W = test(group,L,Ms)
        for (b,c),val in W.items():
            interp = sum(W[B,C]*(b1-b if B==b0 else b-b0)*
                         (c1-c if C==c0 else c-c0) for B,C in corners)
            assert val*(b1-b0)*(c1-c0) == interp
        if a in (2,amax):
            print("corners r,a",r,a,[str(W[M]) for M in corners],flush=True)

for m in range(1,21):
    L = tuple(j*m for j in (5,4,3,2,1))
    W = test("five-row scaled",L,[(4*m+1-b,) for b in range(1,m+1)])
    assert len(set(W.values())) == 1
    if m in (1,5,10,20):
        print("scaled m",m,"linear",next(iter(W.values())),flush=True)

for b in range(2,17):
    for gap in (6,10,20,40):
        a = b+gap
        L = (a+1,a,b+4,b+2,b)
        W = test("five-row cubic",L,[(m,) for m in range(2,b+1)])
        d = list(W.values())
        for _ in range(4):
            d = [v-u for u,v in zip(d,d[1:])]
        assert not any(d)
for group,(n,f,best,dmax) in stats.items():
    z,L,M = best
    print(group,"shapes",n,"full polynomials",f,"max degree",dmax,
          "minimum linear",str(z),"at",L,M)
```
