```python
from math import comb
from fractions import Fraction as F
from collections import Counter
import sympy as sp

z = sp.Symbol("z")

def paving_gamma(r, q, h, a, b):
    n = q*q
    sizes = [r-1, q, h]
    counts = [comb(n, r-1) - a*comb(q, r-1) - b*comb(h, r-1), a, b]
    assert min(counts) >= 0
    ranks = list(range(r-1)) + [r-1]*3 + [r]
    N = len(ranks)
    # Z[t,u] counts type-u subflats in one type-t flat.
    Z = [[int(t == u) for u in range(N)] for t in range(N)]
    for t in range(1, N):
        size = t if t < r-1 else sizes[t-r+1] if t < N-1 else n
        for u in range(min(t, r-1)):
            Z[t][u] = comb(size, u)
    Z[-1][r-1:-1] = counts

    M = [[0]*N for _ in ranks]
    H = [[1]]
    for t in range(N):
        M[t][t] = 1
        for u in range(t):
            M[t][u] = -sum(Z[t][v]*M[v][u] for v in range(u, t))
        if not t:
            continue
        p = [0]*ranks[t]
        for u in range(t):
            d = ranks[t] - ranks[u]
            if not d:
                continue
            # m[j] is the aggregated coefficient of x^j in chi^rev.
            m = [0]*(d+1)
            for v in range(u, t+1):
                m[ranks[v]-ranks[u]] += Z[t][v]*M[v][u]
            assert sum(m) == 0
            partial = 0
            for j in range(d):
                partial += m[j]
                k = (-1)**(d+1)*partial
                for i, c in enumerate(H[u]):
                    p[i+j] += c*k
        assert p == p[::-1]
        H.append(p)
    rem = H[-1][:]
    g = []
    for j in range((r-1)//2+1):
        c = rem[j]
        g.append(c)
        for k in range(r-2*j):
            rem[j+k] -= c*comb(r-1-2*j, k)
    assert not any(rem)
    return tuple(g)

def flag_check(r, q, h, a, b):
    n = q*q
    counts = [(r-1, comb(n,r-1)-a*comb(q,r-1)-b*comb(h,r-1)), (q,a), (h,b)]
    def chains(s, I):
        v = 1
        for i in reversed(I):
            v *= comb(s, i)
            s = i
        return v
    full = (1 << (r-1))-1
    beta = []
    for mask in range(full+1):
        I = [i for i in range(1,r) if mask & (1 << (i-1))]
        beta.append(sum(c*chains(s,I[:-1]) for s,c in counts)
                    if I and I[-1] == r-1 else chains(n,I))
    for j in range(r-1):
        bit = 1 << j
        for mask in range(full+1):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return tuple(g)

def sub(p, q):
    return tuple(x-y for x,y in zip(p,q))

def root_counts(g):
    P = sp.Poly.from_list(list(reversed(g)), gens=z, domain=sp.QQ)
    S = P.sqf_part()
    seq = S.sturm()
    def V(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    vm = V([(-1)**p.degree()*p.LC() for p in seq])
    v0 = V([p.eval(0) for p in seq])
    vp = V([p.LC() for p in seq])
    return P.degree(), S.degree(), vm-v0, vm-vp, (vm,v0,vp)

def polar(p,q):
    return p[1]*q[1] - 2*(p[0]*q[2] + p[2]*q[0])

def min_disc(U,A,B,L):
    def val(a,b):
        g = tuple(u+a*x+b*y for u,x,y in zip(U,A,B))
        return polar(g,g)
    vertices = [(0,0),(L,0),(0,L)]
    candidates = vertices[:]
    for (a,b),(c,d) in zip(vertices,vertices[1:]+vertices[:1]):
        p = tuple(u+a*x+b*y for u,x,y in zip(U,A,B))
        w = tuple((c-a)*x+(d-b)*y for x,y in zip(A,B))
        den = polar(w,w)
        if den:
            t = F(-polar(p,w),den)
            if 0 < t < 1:
                candidates.append((a+t*(c-a),b+t*(d-b)))
    aa,ab,bb = polar(A,A),polar(A,B),polar(B,B)
    ra,rb = -polar(U,A),-polar(U,B)
    det = aa*bb-ab*ab
    if det:
        a,b = F(ra*bb-rb*ab,det),F(aa*rb-ab*ra,det)
        if a > 0 and b > 0 and a+b < L:
            candidates.append((a,b))
    # A singular stationary locus giving an interior minimum also meets an edge.
    return min((val(a,b),a,b) for a,b in candidates)

def signed_eval(g, t):
    # Return denominator^degree * G(-t).
    n,d = t.numerator,t.denominator
    v,scale = g[-1],1
    for c in reversed(g[:-1]):
        scale *= d
        v = -n*v+c*scale
    return v

probes = sorted({F(i,j) for i in range(1,81) for j in range(1,129)}
                | {F(1,2**j) for j in range(8,19)}
                | {F(2**j) for j in range(7,15)})

def separators(polys):
    polys = sorted(set(polys))
    k = len(polys[0])-1
    assert all(len(p)==k+1 and min(p)>0 for p in polys)
    runs = [[1,None]]
    for t in probes:
        vals = [signed_eval(p,t) for p in polys]
        s = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if not s:
            continue
        if s != runs[-1][0]:
            runs.append([s,t])
        elif len(runs)>1:
            prev = runs[-1][1]
            if t.numerator+t.denominator < prev.numerator+prev.denominator:
                runs[-1][1] = t
    if runs[-1][0] != (-1)**k:
        runs.append([(-1)**k,None])
    if len(runs) != k+1:
        return None
    pts = [t for _,t in runs[1:-1]]
    margins = [min((-1)**i*signed_eval(p,t) for p in polys)
               for i,t in enumerate(pts,1)]
    assert min(margins)>0
    return [str(-t) for t in pts], margins

for r in (6,9,11):
    families = {}
    stats = Counter()
    for q in (17,67,257):
        L = q**(r-1)
        for h in (r,(q+r)//2):
            def direct(a,b):
                return paving_gamma(r,q,h,a,b)
            U = direct(0,0)
            A,B = sub(direct(1,0),U),sub(direct(0,1),U)
            def G(a,b):
                return tuple(u+a*x+b*y for u,x,y in zip(U,A,B))
            vertices = [G(0,0),G(L,0),G(0,L)]
            for (a,b),g in zip([(0,0),(L,0),(0,L)], vertices):
                assert g == direct(a,b) == flag_check(r,q,h,a,b)
            assert all(min(p)>0 for p in vertices)
            families[q,h] = vertices
            if q==17 and h==r:
                print("affine benchmark r,q,h", (r,q,h), "U,A,B", U,A,B)
            if r==6:
                D,a,b = min_disc(U,A,B,L)
                print("rank 6 minimum q,h,D,a,b:", q,h,str(D),str(a),str(b))
                if D < 0:
                    for i in range(max(0,int(a)-2),min(L,int(a)+3)+1):
                        for j in range(max(0,int(b)-2),min(L-i,int(b)+3)+1):
                            v = direct(i,j)
                            if polar(v,v)<0:
                                assert v == flag_check(r,q,h,i,j)
                                print("CERTIFIED FAILURE",r,q,h,i,j,v,polar(v,v),root_counts(v))
                                raise SystemExit
            else:
                for i in range(9):
                    for j in range(9-i):
                        a,b = i*L//8,j*L//8
                        v = G(a,b)
                        degree,sqdeg,negative,real,variations = root_counts(v)
                        stats[degree,sqdeg,negative,real,variations] += 1
                        if real < sqdeg:
                            p = direct(a,b)
                            assert p == v == flag_check(r,q,h,a,b)
                            print("CERTIFIED FAILURE",r,q,h,a,b,p,root_counts(p))
                            raise SystemExit
    if stats:
        print("grid r,(degree,squarefree degree,negative roots,real roots,Sturm variations):",r,dict(stats))
    common = separators([p for triple in families.values() for p in triple])
    print("rank",r,"shared separators from 0 toward -infinity, minimum signed cleared values:",common)
    if common is None:
        for key,triple in families.items():
            print("triangle separators",r,key,separators(triple))
```
