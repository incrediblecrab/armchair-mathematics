```python
from itertools import permutations, accumulate
from functools import lru_cache
from math import comb, factorial, prod
from collections import Counter
import time

try:
    from gmpy2 import mpz as Z
except ImportError:
    try:
        from flint import fmpz as Z
    except ImportError:
        Z = int

start = time.monotonic()
delta = (2, 1, 0)
cases = [
    (3, 8, [((10, 8, 6), (3, 2, 1)), ((11, 8, 5), (3, 2, 1))]),
    (3, 6, [((13, 3, 2), (2, 2, 1, 1))]),
    (4, 8, [((12, 11, 9), (4, 2, 1))]),
]

def parts(n, cap):
    if not n:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for p in parts(n-i, i):
            yield (i,) + p

def beads(p):
    return tuple(a + len(p)-1-i for i, a in enumerate(p))

@lru_cache(None)
def char(b, rho):
    if not rho:
        return 1
    r = rho[0]
    v = 0
    for i, x in enumerate(b):
        y = x-r
        if y >= 0 and y not in b:
            c = tuple(sorted(b[:i]+b[i+1:]+(y,), reverse=True))
            v += (-1)**sum(y < z < x for z in b) * char(c, rho[1:])
    return v

def dominates(p, m):
    return p[0] >= m[0] and p[2] <= m[2]

def bounds(m):
    return sum(comb(a, 2) for a in m), sum((i+1)*a for i, a in enumerate(m))

def table(M, L, mus):
    n = M*L
    shapes = sorted((a,b,n-a-b) for a in range(n+1) for b in range(a+1)
                    if 0 <= n-a-b <= b and any(dominates((a,b,n-a-b), m) for m in mus))
    idx = {p:i for i,p in enumerate(shapes)}
    tar = beads((L,)*M)
    rows = []
    for rho in parts(n, M+L-1):
        x = char(tar, rho) * (-1)**(n-len(rho))
        if not x:
            continue
        z = prod(r**c*factorial(c) for r,c in Counter(rho).items())
        entries = [(i, ch) for i,p in enumerate(shapes) if (ch := char(beads(p), rho))]
        if entries:
            rows.append((rho, x*(factorial(n)//z), entries))
    # Coefficients in Delta D m_beta and Delta m_beta, with
    # Delta D = sum_i Delta(y_1,...,t*y_i,...,y_3) T_{q,i}.
    edges = []
    for j,p in enumerate(shapes):
        col = {}
        for a in set(permutations(p)):
            for e in permutations(delta):
                g = tuple(a[i]+e[i]-delta[i] for i in range(3))
                u = idx.get(g)
                if u is None or u >= j:
                    continue
                sign = (-1)**sum(e[i]<e[h] for i in range(3) for h in range(i+1,3))
                mult, terms = col.setdefault(u, [0, Counter()])
                col[u][0] += sign
                for i in range(3):
                    terms[a[i],e[i]] += sign
        edges.append(col)
    char.cache_clear()
    return shapes, rows, edges

def project(data, M, L, mus, W, K):
    # Return F(2^W, 2^(WK)) exactly, without interpolation or modular lifting.
    shapes, rows, edges = data
    n = M*L
    one = Z(1)
    target = [Z(0) for _ in shapes]
    for rho, scalar, entries in rows:
        a = b = one
        for r in rho:
            a = (a << (W*K*r))-a
            b = (b << (W*r))-b
        v = (a//b)*scalar
        for i,c in entries:
            target[i] += v*c
    # target[beta]/n! = [s_beta(Y)] s_lambda[(1-t)Y/(1-q)].
    esh = [[W*(a+K*e) for a,e in zip(p,delta)] for p in shapes]
    eig = [sum(one << s for s in ss) for ss in esh]
    results = []
    for m in mus:
        im = shapes.index(m)
        norm = one
        for i,row in enumerate(m):
            for j in range(1,row+1):
                leg = sum(z>=j for z in m[i+1:])
                norm *= 1-(one << (W*(row-j+1+K*leg)))
        v = [Z(0) for _ in shapes]
        v[im] = norm
        for b,p in enumerate(shapes):
            if b <= im or not dominates(p,m):
                continue
            num = Z(0)
            for a,(mult,terms) in edges[b].items():
                if not v[a]:
                    continue
                for (u,e),c in terms.items():
                    if c:
                        num += (v[a] << (W*(u+K*e)))*c
                if mult:
                    num -= mult*sum(v[a] << s for s in esh[im])
            # c'_mu [P_mu]s_beta is integral by Macdonald duality.
            v[b], rem = divmod(num, eig[im]-eig[b])
            assert rem == 0
        total, rem = divmod(sum(x*y for x,y in zip(v,target) if x and y), factorial(n))
        assert rem == 0
        results.append(total)
    return results

def decode(v, W, length):
    v = int(v)
    base = 1 << W
    mask = base-1
    out = []
    for _ in range(length):
        c = v & mask
        if c >= base//2:
            c -= base
        out.append(c)
        v = (v-c) >> W
    assert v == 0
    return out

def strip(F, b):
    f = F.copy()
    for j,mult in enumerate(b,1):
        for _ in range(mult):
            rem, g = f.copy(), {}
            for i in range(max(t for a,t in f),0,-1):
                for a,c in list(rem.get(i, {}).items()) if False else []:
                    pass
                for a in [a for a,t in rem if t==i]:
                    c = rem.pop((a,i))
                    g[a,i-1] = -c
                    key = (a+j,i-1)
                    rem[key] = rem.get(key,0)+c
                    if not rem[key]:
                        del rem[key]
            if rem:
                key = min(rem)
                raise ArithmeticError(("nonzero root remainder",j,key,rem[key]))
            f = g
    return f

def normalized(F, k, n, D):
    vec = [0]*(D+1)
    for (a,i),c in F.items():
        d = a+k*i
        if d<=D:
            vec[d] += c
    for _ in range(n):
        vec = list(accumulate(vec))
    return vec

def diffs(v):
    a = []
    while v:
        a.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return a

def test_band(F,G,b,m):
    n = sum(m)
    S = sum(j*c for j,c in enumerate(b,1))
    A,_ = bounds(m)
    H = A+S+2
    # h and u=k-1-h. Both below H is the finite square.
    # Check via the requested stripped expression, including a comparison
    # against the unstripped coefficients at every tested position.
    totals = Counter()
    initial = []
    for k in range(len(b)+1,2*H):
        dmax = 3*k-1
        z = [0]*(dmax+1)
        for (a,i),c in G.items():
            if i<=2 and a+k*i<=dmax:
                z[a+k*i] += c
        for j,c in enumerate(b,1):
            step = k-j
            for _ in range(c):
                for d in range(dmax,step-1,-1):
                    z[d] -= z[d-step]
        for _ in range(n):
            z = list(accumulate(z))
        w = normalized(F,k,n,S+dmax)
        vals = z[2*k:]
        assert vals == w[S+2*k:]
        totals.update((c>0)-(c<0) for c in vals)
        if k<=len(b)+4:
            initial.append((k,vals))
    print("band",m,"k range",(len(b)+1,2*H-1),"sign counts",dict(totals),
          "first bands",initial,flush=True)
    # Outside the finite square, [q^d]N is a polynomial on each strip:
    # d-i*k-a = (2-i)u+(3-i)h+2-i+S-a.
    # Only i<=3 can enter. Test all forward-difference coefficients.
    maxarg = S+5*(H+n)+8
    layer = []
    for i in range(4):
        z = [0]*(maxarg+1)
        for (a,t),c in F.items():
            if t==i:
                z[a] = c
        for _ in range(n):
            z = list(accumulate(z))
        layer.append(z)
    def val(h,u):
        k = h+u+1
        d = S+2*k+h
        return sum(layer[i][d-i*k] for i in range(4) if d>=i*k)
    coef = []
    for j in range(H):
        coef.extend(diffs([val(j,H+i) for i in range(n)]))
        coef.extend(diffs([val(H+i,j) for i in range(n)]))
    square = [diffs([val(H+i,H+j) for j in range(n)]) for i in range(n)]
    for j in range(n):
        coef.extend(diffs([r[j] for r in square]))
    print("infinite-strip Newton certificate",m,"cutoff",H,"count",len(coef),
          "min",min(coef),"negative",sum(x<0 for x in coef),
          "zero",coef.count(0),flush=True)

for M,L,spec in cases:
    mus = [m for m,b in spec]
    data = table(M,L,mus)
    n = M*L
    # Alternant extraction in L variables and (2.5) give
    # |[q^a t^i]F| <= L! (2L)^n; deg_q <= A, deg_t <= B.
    height = factorial(L)*(2*L)**n
    W = height.bit_length()+2
    K = 1+max(bounds(m)[0] for m in mus)
    print("projecting",(M,L),"shapes",len(data[0]),"classes",len(data[1]),
          "digit bits",W,"stride",K,flush=True)
    packed = project(data,M,L,mus,W,K)
    for (m,b),v in zip(spec,packed):
        A,B = bounds(m)
        ds = decode(v,W,K*(B+1))
        F = {(i%K,i//K):c for i,c in enumerate(ds) if c}
        assert all(a<=A and abs(c)<=height for (a,t),c in F.items())
        G = strip(F,b)
        print("exact division",m,b,"terms F,G",len(F),len(G),
              "G layers (valuation,leading coefficient,min coefficient)",
              [(min(a for a,t in G if t==i),
                G[min(a for a,t in G if t==i),i],
                min(c for (a,t),c in G.items() if t==i)) for i in range(3)],
              "elapsed",round(time.monotonic()-start,1),flush=True)
        test_band(F,G,b,m)
        if m==(12,11,9):
            for k in (4,5,6):
                D = A+B*k-n
                assert D == 125+61*k
                # A priori digit bound for normalized coefficients through D.
                V = (height*(A+1)*(B+1)*comb(D+n-1,n-1)).bit_length()+2
                direct, = project(data,M,L,[m],V,k)
                direct,rem = divmod(direct,(1-(Z(1)<<V))**n)
                assert rem==0
                cs = decode(direct,V,D+1)
                assert cs==normalized(F,k,n,D) and cs==cs[::-1]
                nz = [i for i,c in enumerate(cs) if c]
                mid = cs[:D//2+1]
                print("direct",m,k,"midpoint",D//2,"support endpoints",
                      (nz[0],nz[-1]),"first 5",cs[nz[0]:nz[0]+5],
                      "mid coefficient",mid[-1],"negative",sum(c<0 for c in mid),
                      "zero",mid.count(0),"weakly increasing",
                      all(x<=y for x,y in zip(mid,mid[1:])),flush=True)
print("done",round(time.monotonic()-start,1),flush=True)
```
