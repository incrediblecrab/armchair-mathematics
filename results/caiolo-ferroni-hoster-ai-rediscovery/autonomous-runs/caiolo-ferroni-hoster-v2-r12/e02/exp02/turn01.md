```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd
import sympy as sp

points = range(1, 16)
bit = lambda p: 1 << (p - 1)
lines = sorted({bit(i) | bit(j) | bit(i ^ j) for i, j in combinations(points, 2)})
planes = [sum(bit(i) for i in points if not (i & h).bit_count() % 2) for h in points]
extras = [i for i in points if i not in (1, 2, 4, 8)]
def baseflags(mask):
    B = sum(map(bit, (1, 2, 4, 8))) + sum(bit(p) for j, p in enumerate(extras) if mask >> j & 1)
    L = [(l, (l & B).bit_count()) for l in lines if (l & B).bit_count() >= 2]
    planesB = [h for h in planes if (h & B).bit_count() >= 3 and not any((h & B) & ~l == 0 for l in lines)]
    incid = [n for h in planesB for l, n in L if not l & ~h]
    return (1, B.bit_count(), len(L), sum(n for l, n in L), len(planesB),
            sum((h & B).bit_count() for h in planesB), len(incid), sum(incid))
groups = defaultdict(list)
for mask in range(2048):
    groups[baseflags(mask)].append(mask)
assert baseflags(0) == (1,4,6,12,4,12,12,24)
assert baseflags(2047) == (1,15,35,105,15,105,105,315)
print("distinct flag vectors:", len(groups), flush=True)

def gauss(n, q):
    A = [[1]]
    for i in range(1, n+1):
        p = A[-1]
        A.append([1] + [p[j-1] + q**j*p[j] for j in range(1,i)] + [1])
    return A

def gamma(H):
    n = len(H)-1
    g = []
    for k in range(n//2+1):
        g.append(H[k] - sum(g[j]*comb(n-2*j,k-j) for j in range(k)))
    assert all(H[k] == sum(g[j]*comb(n-2*j,k-j) for j in range(min(k,n-k)+1)) for k in range(n+1))
    return g

def weights(s, q):
    A = gauss(s,q)
    F = {}
    for w in range(1,5):
        for a in range(s+1):
            t = a+w
            last = (a,w) == (s,4)
            # F=C^{-1}; at the last state calculate H=F Z(-x).
            # For a proper predecessor the geometric sum then loses its last term.
            R = [[0]*(t+1-last) for _ in range(1<<(w-1))]
            R[0][:] = [(-1)**(t+1)]*len(R[0])  # the unique bottom
            for j in range(1,w+1):
                for b in range(a+1):
                    gap = t-b-j
                    if not gap:
                        continue
                    v = (-1)**(gap+1)*A[a][b]*q**((a-b)*j)
                    flag = 0 if j==w else 1<<(j-1)
                    width = gap+1-last
                    for h,P in enumerate(F[b,j]):
                        row = R[h | flag]
                        acc = 0
                        for i in range(len(row)):
                            if i < len(P):
                                acc += P[i]
                            if 0 <= i-width < len(P):
                                acc -= P[i-width]
                            row[i] += v*acc
            if last:
                return [gamma(row) for row in R]
            F[a,w] = R

def interp(values):
    out = [0]*len(values)
    basis = [1]
    for k in range(len(out)):
        c, rem = divmod(values[0], factorial(k))
        assert not rem
        for j,t in enumerate(basis):
            out[j] += c*t
        values = [b-a for a,b in zip(values, values[1:])]
        basis = [a-k*b for a,b in zip([0]+basis,basis+[0])]
    return out

def ev(P, x):
    v = 0
    for a in reversed(P):
        v = x*v+a
    return v

def deleted_control(s):
    r = s+4
    A = gauss(r,2)
    f = []
    for T in range(1<<(r-1)):
        J = [j for j in range(1,r) if T>>(j-1)&1]
        if not J:
            f.append(1)
            continue
        j = J[0]
        v = A[r][j] - (A[s][j] if j<=s else 0)
        for k in J[1:]:
            v *= A[r-j][k-j]
            j = k
        f.append(v)
    for j in range(r-1):
        for T in range(len(f)):
            if T>>j&1:
                f[T] -= f[T^(1<<j)]
    g = [0]*((r-1)//2+1)
    for S in range(1<<(r-2)):
        if not (S & (S<<1)):
            g[S.bit_count()] += f[len(f)-1-S]
    return g

def primitive(P):
    h = gcd(*P)
    return tuple(v//h for v in P)

def variations(signs):
    signs = [v for v in signs if v]
    return sum(a*b < 0 for a,b in zip(signs,signs[1:]))

def sturm(P):
    # Descending coefficients. Pseudo-division uses only positive rescalings.
    P = primitive(P)
    d = len(P)-1
    seq = [P]
    if d:
        seq.append(primitive([a*(d-i) for i,a in enumerate(P[:-1])]))
    while len(seq[-1])>1:
        R, B = list(seq[-2]), seq[-1]
        while len(R)>=len(B):
            a,c = R[0],B[0]
            R = [abs(c)*v - (a if c>0 else -a)*(B[i] if i<len(B) else 0) for i,v in enumerate(R)]
            while R and not R[0]:
                R.pop(0)
            if R:
                R = list(primitive(R))
        if not R:
            break
        seq.append(tuple(-v for v in R))
    return (variations([(-1)**(len(p)-1)*p[0] for p in seq]),
            variations([p[-1] for p in seq]),
            variations([p[0] for p in seq]), len(seq[-1])-1)

def newton_edges(polys):
    pts = []
    for i,p in enumerate(reversed(polys)):
        e = max(k for k,c in enumerate(p) if c)
        pts.append((i,e,p[e]))
    slopes = {Fraction(b[1]-a[1],b[0]-a[0]) for a,b in combinations(pts,2)}
    for t in sorted(slopes, reverse=True):
        E = max(e-t*i for i,e,c in pts)
        on = {i:c for i,e,c in pts if e-t*i==E}
        if len(on)>1:
            raw = tuple(on.get(j,0) for j in range(max(on),min(on)-1,-1))
            yield str(t), str(E), min(on), raw

allpolys = {}
for s in (5,7):
    d = (s+3)//2
    D = 4*s+comb(s,2)  # Gaussian step degree (a-b)(b+j), summed down a chain
    samples = [weights(s,q) for q in range(D+1)]
    W = [[interp([v[h][k] for v in samples]) for k in range(d+1)] for h in range(8)]
    assert [[ev(p,256) for p in row] for row in W] == weights(s,256)
    outcomes = Counter()
    edgeprofiles = Counter()
    edgetypes = defaultdict(dict)
    for flags, masks in groups.items():
        P = [[sum(flags[h]*W[h][k][i] for h in range(8)) for i in range(D+1)] for k in range(d+1)]
        allpolys[s,flags] = P
        for m in (1,2,4,8):
            g = [ev(p,1<<m) for p in P]
            assert min(g)>0
            a,b,c,gcddeg = sturm(g)
            outcomes[m,a-b,b-c,gcddeg] += len(masks)
            if a-c < d-gcddeg:
                x = sp.symbols('x')
                H = sp.Poly(sum(v*x**k*(1+x)**(2*d-2*k) for k,v in enumerate(g)),x)
                print("HIT mask,s,m,flags,Q,H, H square-free Sturm:",masks[0],s,m,flags,g,H.all_coeffs(),
                      sturm(list(map(int,H.sqf_part().all_coeffs()))),flush=True)
                raise SystemExit
            if m==1 and 2047 in masks:
                assert g==deleted_control(s)
                print("full binary control",s,g,flush=True)
        profile = []
        for t,E,i,raw in newton_edges(P):
            p = primitive(raw)
            a,b,c,gcddeg = sturm(p)
            profile.append((t,len(p)-1,a-b,b-c,gcddeg))
            edgetypes[t,len(p)-1].setdefault(p,(masks[0],E,i,raw))
        edgeprofiles[tuple(profile)] += len(masks)
    print("s =",s,"finite (m,negative,positive,gcd degree):",dict(outcomes),flush=True)
    print("Newton profiles (scale exponent, edge degree, negative, positive, gcd degree):",dict(edgeprofiles),flush=True)
    for key,polys in edgetypes.items():
        print("edge",key,"distinct primitive polynomials",len(polys),"examples (primitive descending; mask, exponent, removed z power, raw):",
              list(polys.items())[:3],flush=True)
```
