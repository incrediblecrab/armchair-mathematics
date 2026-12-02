```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb
import numpy as np
import sympy as sy

t = sy.Symbol("t")
N = 9  # affine dimensions 4,...,9 give ambient matroid ranks 5,...,10

@lru_cache(None)
def sturm(g):
    p = sy.Poly.from_list(g[::-1], t, domain=sy.QQ)
    s = p.sqf_part()
    chain = s.sturm()
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    left = variations([a.LC() * (-1)**a.degree() for a in chain])
    right = variations([a.TC() for a in chain])
    return s.degree(), left, right

def tables(q):
    squares = {i*i % q for i in range(1, q)}
    ns = min(set(range(1, q)) - squares)
    def leg(a):
        return 1 if a % q in squares else -1
    def linecount(d):
        return (q**d-1)//(q-1)

    # (k,e,c): quadratic rank, determinant character, centered constant.
    # c=None means a nonzero linear term on the radical, normalized to z_1.
    types = [[(k,e,c) for k in range(n+1)
              for e in ((1,-1) if k else (1,))
              for c in (list(range(q)) + ([None] if k<n else []))]
             for n in range(N+1)]
    index = [{v:i for i,v in enumerate(row)} for row in types]

    @lru_cache(None)
    def norms(k,e):
        v = [1] + [0]*(q-1)
        for j in range(k):
            a = ns if j == k-1 and e == -1 else 1
            v = [sum(v[(b-a*x*x) % q] for x in range(q)) for b in range(q)]
        return v

    M, children = {}, [[]]
    for n in range(N+1):
        m = len(types[n])
        M[n,n] = np.eye(m, dtype=object)
        if not n:
            continue
        D = np.zeros((m,len(types[n-1])), dtype=object)
        for i,(k,e,c) in enumerate(types[n]):
            s = n-k
            raw = Counter()  # count (nonzero normal, offset), then divide by q-1
            if s:
                if c is not None:
                    raw[k,e,c] += q**(k+1)*(q**s-1)
                else:
                    if s >= 2:
                        raw[k,e,None] += q**(k+1)*(q**s-q)
                    for b in range(q):
                        raw[k,e,b] += (q-1)*q**k
            if k:
                v = norms(k,e)
                for a in range(1,q):
                    if v[a]:
                        for b in range(q):
                            cp = None if c is None else (c+b*b*pow(a,-1,q)) % q
                            raw[k-1,e*leg(a),cp] += v[a]
                if v[0] > 1:
                    ep = e*leg(-1)
                    raw[k-2,ep,c] += v[0]-1
                    raw[k-2,ep,None] += (q-1)*(v[0]-1)
            for u, num in raw.items():
                assert num % (q-1) == 0
                D[i,index[n-1][u]] = num//(q-1)
            assert sum(D[i]) == q*linecount(n)
        children.append([list(np.flatnonzero(row)) for row in D])
        M[n,n-1] = D
        for j in range(n-2,-1,-1):
            a = D @ M[n-1,j]
            divisor = linecount(n-j)
            assert not np.any(a % divisor)
            M[n,j] = a // divisor
        for i,(k,e,c) in enumerate(types[n]):
            expected = ([q**(n-1)]*q if c is None else
                        [q**(n-k)*norms(k,e)[(b-c)%q] for b in range(q)])
            assert list(M[n,0][i]) == expected
    return ns,types,M,children

def mask_orbits(q):
    unseen = set(range(1, (1<<q)-1))
    while unseen:
        mask = min(unseen)
        S = tuple(i for i in range(q) if mask>>i & 1)
        orbit = {sum(1 << ((a*x+b)%q) for x in S)
                 for a in range(1,q) for b in range(q)}
        assert orbit <= unseen
        unseen -= orbit
        yield S,len(orbit)

def spans(S,M,children):
    accept = np.array([int(i in S) for i in range(M[0,0].shape[0])], dtype=object)
    pts = [M[n,0] @ accept for n in range(N+1)]
    sp = [np.array([bool(v) for v in pts[0]])]
    for n in range(1,N+1):
        sp.append(np.array([pts[n][i] > max(pts[n-1][a] for a in row)
                            for i,row in enumerate(children[n])]))
    return pts,sp

def gamma_rows(n,F):
    b = F.copy()
    for j in range(n):
        k = 1<<j
        z = b.reshape(b.shape[0],-1,2*k)
        z[:,:,k:] -= z[:,:,:k]
    assert np.min(b) >= 0
    full = (1<<n)-1
    out = np.zeros((len(F),1+n//2),dtype=object)
    for s in range(1<<max(0,n-1)):
        if not s & (s<<1):
            out[:,s.bit_count()] += b[:,full^s]
    return out

def expand(g,n):
    return tuple(sum(a*comb(n-2*j,i-j) for j,a in enumerate(g)
                     if 0 <= i-j <= n-2*j) for i in range(n+1))

def kernel(n,top,M,sp):
    # Downward type matrices: Z[i,j] counts subflats of type j inside i.
    # Their multiplication reverses incidence convolution.
    nodes = [(-1,0)] + [(d,a) for d in range(n+1)
                         for a in range(len(sp[d])) if sp[d][a] and M[n,d][top,a]]
    ranks = [d+1 for d,a in nodes]
    mu, H = [{0:1}], [(1,)]
    for i,(d,a) in enumerate(nodes[1:],1):
        z = {0:1,i:1}
        for j,(b,v) in enumerate(nodes[1:i],1):
            if b<d and M[d,b][a,v]:
                z[j] = M[d,b][a,v]
        u = Counter({i:1})
        for j,m in z.items():
            if j != i:
                for v,c in mu[j].items():
                    u[v] -= m*c
        mu.append({v:c for v,c in u.items() if c})
        raw = {}
        for j,m in z.items():
            for v,c in mu[j].items():
                if v != i:
                    if v not in raw:
                        raw[v] = [0]*(ranks[i]-ranks[v]+1)
                    raw[v][ranks[j]-ranks[v]] += m*c
        h = [0]*ranks[i]
        for v,p in raw.items():
            assert sum(p) == 0
            sign = (-1)**(ranks[i]-ranks[v])
            quotient = 0
            for b,c in enumerate(p[:-1]):
                quotient -= sign*c
                for j,y in enumerate(H[v]):
                    h[b+j] += quotient*y
        H.append(tuple(h))
    return H[-1]

def common_cuts(polys):
    ds = {len(g)-1 for g in polys}
    if len(ds) != 1:
        return "mixed degrees"
    d = ds.pop()
    # List positive magnitudes, in order away from zero. Require exact signs.
    grid = sorted({Fraction(a,b) for a in range(1,49) for b in range(1,33)}
                  | {Fraction(1,2**i) for i in range(6,15)}
                  | {Fraction(2**i) for i in range(6,15)})
    cuts = []
    pos = 0
    for j in range(1,d):
        run = []
        while pos < len(grid):
            v = grid[pos]
            weights = [(-v.numerator)**i*v.denominator**(d-i) for i in range(d+1)]
            ok = all((-1)**j*sum(a*b for a,b in zip(g,weights)) > 0 for g in polys)
            if not ok and run:
                break
            if ok:
                run.append(v)
            pos += 1
        if not run:
            return "no common cuts on grid"
        cuts.append(str(-min(run,key=lambda v:(v.numerator+v.denominator,v))))
    return cuts

def sweep(q):
    ns,types,M,children = tables(q)
    full,allcases,empty,rep = (Counter() for _ in range(4))
    distinct = defaultdict(set)
    best = {}
    norbits = 0
    for S,weight in mask_orbits(q):
        norbits += 1
        pts,sp = spans(S,M,children)
        flags,actual = [],[]
        for n in range(N+1):
            F = np.ones((len(types[n]),1<<n), dtype=object)
            for j in range(n):
                F[:,1<<j:1<<(j+1)] = M[n,j] @ flags[j]
            F[~sp[n],:] = 0
            flags.append(F)
            G = gamma_rows(n,F)
            result = []
            for i,typ in enumerate(types[n]):
                if sp[n][i]:
                    g = tuple(map(int,G[i]))
                    while len(g)>1 and not g[-1]:
                        g = g[:-1]
                    rk = n+1
                    assert g[0]>0
                    sd,vl,vr = sturm(g)
                    if vl-vr != sd:
                        h = kernel(n,i,M,sp)
                        assert h == expand(g,n)
                        print("VERIFIED DEFICIT q,r,least_nonsquare,type,S,npoints,G,H,"
                              "squarefree_degree,V(-inf),V(0):",
                              q,rk,ns,typ,S,pts[n][i],g,h,sd,vl,vr,flush=True)
                        return False
                    if q==3 and n==4 and typ==(0,1,None) and len(S)==2:
                        h = kernel(n,i,M,sp)
                        assert h == expand(g,n) == (16640,117341,212840,117341,16640)
                    if n>=4:
                        full[n] += weight
                        rep[n] += weight*(sd != len(g)-1)
                        distinct[n].add(g)
                        for j in range(1,len(g)-1):
                            v = Fraction(g[j]**2,g[j-1]*g[j+1])
                            if n not in best or v < best[n][0]:
                                best[n] = (v,typ,S,g,int(pts[n][i]),j)
                elif pts[n][i] == 0:
                    rk,g = 0,(1,)
                else:
                    prev = {actual[n-1][a] for a in children[n][i]
                            if pts[n-1][a]==pts[n][i]}
                    assert len(prev)==1
                    rk,g = prev.pop()
                result.append((rk,g))
                if n>=4:
                    allcases[n] += weight
                    empty[n] += weight*(rk==0)
            actual.append(result)
    dims = list(range(4,N+1))
    assert all(allcases[n] == len(types[n])*((1<<q)-2) for n in dims)
    print("q,least_nonsquare,S_orbits:",q,ns,norbits)
    for name,row in (("all",allcases),("spanning",full),("empty",empty),
                     ("spanning_with_repeated_G_root",rep)):
        print(name,[row[n] for n in dims])
    print("distinct spanning G by rank:",[len(distinct[n]) for n in dims])
    print("floor(1000 * least adjacent gamma ratio) by rank:",
          [int(1000*best[n][0]) for n in dims])
    v,typ,S,g,m,j = best[4]
    _,sp = spans(S,M,children)
    h = kernel(4,types[4].index(typ),M,sp)
    assert h == expand(g,4)
    print("rank5 minimum B^2/(AC), type,S,points,G,H,Sturm(deg,V-,V0):",
          str(v),typ,S,m,g,h,sturm(g))
    for n in dims:
        print("rank",n+1,"common negative cuts starting from 0:",common_cuts(distinct[n]))
    print("FIELD COMPLETE",q,flush=True)
    return True

for q in (3,5,7):
    if not sweep(q):
        break
```
