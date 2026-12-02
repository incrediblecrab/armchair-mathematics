```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, floor, log2, sqrt
from random import Random
import numpy as np

# Compare the four matrix types on identical exteriors and cuts, now
# allowing the full fourth line over F_11 as well as over F_5 and F_7.
N = 30
C = [[comb(i,j) for j in range(i+1)] for i in range(N+1)]
X = 1 << ((factorial(N) << N).bit_length()+2)
V = [(-X)**i for i in range(N+1)]
D = [(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(N+1)]

@cache
def rank(a,b,c):
    return min(4,min(3,min(a,2)+b)+c)

@cache
def h(a,b,c):
    r = rank(a,b,c)
    if ((a and rank(a-1,b,c)<r) or (b and rank(a,b-1,c)<r)
        or (c and rank(a,b,c-1)<r)):
        return None
    t = a+b+c-r
    z = [0]*(t+1)
    for i,bi in enumerate(C[a]):
        for j,bj in enumerate(C[b]):
            for k in range(c+1-(i==a and j==b)):
                u = h(i,j,k)
                if u is not None:
                    z[t-i-j-k+rank(i,j,k)] += bi*bj*C[c][k]*u
    return V[t]-sum(v*d for v,d in zip(z,D) if v)

@cache
def nested(n,l,p):
    H = h(l,p-l,n-p)
    d = n-5
    co = []
    for _ in range(d+1):
        H,u = divmod(H,X)
        co.append(u)
    assert H==0 and co==co[::-1]
    g = []
    for i in range(d//2+1):
        g.append(co[i]-sum(v*C[d-2*j][i-j] for j,v in enumerate(g)))
    return tuple(g)

@cache
def scale(n):
    return factorial(n)**3

@cache
def weight(n,l,p):
    f = Counter()
    f[l,p] += 1
    f[2,p] += comb(p,2)-comb(l,2)
    f[l,l+1] += n-p
    f[2,l+1] += l*(n-p)
    f[2,3] += 3*(comb(n,3)-comb(p,3)-(n-p)*comb(l,2))
    diag = f.pop((l,p))
    g = [scale(n)*u for u in nested(n,l,p)]
    for (i,j),m in f.items():
        if m:
            for k,u in enumerate(weight(n,i,j)):
                g[k] -= m*u
    assert all(v%diag==0 for v in g)
    return tuple(v//diag for v in g)

def ev(g,c):
    a,b = c
    return sum(v*(-a)**i*b**(len(g)-1-i) for i,v in enumerate(g))

@cache
def cuts(n):
    g = nested(n,2,3)
    roots = np.roots(np.array(g[::-1],dtype=float))
    assert all(z.real<0 and abs(z.imag)<1e-10 for z in roots)
    mags = sorted(-z.real for z in roots)
    out = [(0,1)]
    for lo,hi in zip(mags,mags[1:]):
        z = sqrt(lo*hi)
        den = 1 << max(0,12-floor(log2(z)))
        f = Fraction(round(z*den),den)
        out.append((f.numerator,f.denominator))
    out.append((1,0))
    u = [(-1)**i*ev(g,c) for i,c in enumerate(out)]
    assert len(out)==len(g) and min(u)>0
    return out,u

def mask(S):
    return sum(1<<j for j in S)

def geometry(q,A):
    a,b,c,d = A
    dirs = [(1,t) for t in range(q)]+[(0,1)]
    pts = ([(u,v,0,0) for u,v in dirs]+[(0,0,u,v) for u,v in dirs]
           +[(u,v,u,v) for u,v in dirs]
           +[(u,v,(a*u+b*v)%q,(c*u+d*v)%q) for u,v in dirs])
    def norm(v):
        t = pow(next(z%q for z in v if z%q),-1,q)
        return tuple(z*t%q for z in v)
    idx = {norm(v):1<<i for i,v in enumerate(pts)}
    assert len(idx)==len(pts)
    long = set()
    for i,j in combinations(range(len(pts)),2):
        u,v = pts[i],pts[j]
        L = 1<<j
        for t in range(q):
            L |= idx.get(norm(tuple(x+t*y for x,y in zip(u,v))),0)
        if L.bit_count()>=3:
            long.add(L)
    planes = set()
    for i in range(4):
        for tail in product(range(q),repeat=3-i):
            a = (0,)*i+(1,)+tail
            P = mask(j for j,v in enumerate(pts) if sum(x*y for x,y in zip(a,v))%q==0)
            if P.bit_count()>=4 and P not in long:
                planes.add(P)
    return long,planes

def profiler(q,ext,long,planes):
    s = q+1
    e = sum(map(len,ext))
    E = sum(mask(T)<<(s*i) for i,T in enumerate(ext))
    avail = E | (((1<<s)-1)<<(3*s))
    Ls = [L for L in long if (L&avail).bit_count()>=3]
    ls = [((L&E).bit_count(),L>>(3*s)) for L in Ls]
    ps = []
    for P in planes:
        if (P&avail).bit_count()<4:
            continue
        inc = tuple(i for i,L in enumerate(Ls) if P&L==L)
        if not any((P&avail)&~Ls[i]==0 for i in inc):
            ps.append(((P&E).bit_count(),P>>(3*s),inc))
    @cache
    def read(B):
        n = e+B.bit_count()
        sizes = [a+(b&B).bit_count() for a,b in ls]
        ordinary = comb(n,3)-sum(comb(l,3) for l in sizes)
        f = Counter()
        for a,b,inc in ps:
            p = a+(b&B).bit_count()
            if p<4:
                continue
            inside = [sizes[i] for i in inc if sizes[i]>=3]
            if p in inside:
                continue
            ordinary -= comb(p,3)-sum(comb(l,3) for l in inside)
            f[2,p] += comb(p,2)-sum(comb(l,2) for l in inside)
            for l in inside:
                f[l,p] += 1
        assert ordinary>=0
        f[2,3] += 3*ordinary
        g = [0]*len(nested(n,2,3))
        for (l,p),m in f.items():
            if m:
                for i,u in enumerate(weight(n,l,p)):
                    g[i] += m*u
        assert all(u%scale(n)==0 for u in g)
        return tuple(u//scale(n) for u in g)
    return read

def sub(a,b):
    return tuple(x-y for x,y in zip(a,b))

tot = Counter()
comp = Counter()
worst = {}
strongest_reversal = {}
for q in (5,7,11):
    s = q+1
    ns = next(d for d in range(2,q) if pow(d,(q-1)//2,q)==q-1)
    matrices = dict(scalar=(2,0,0,2),split=(2,0,0,3),
                    Jordan=(2,1,0,2),irreducible=(0,ns,1,0))
    geoms = {tag:geometry(q,A) for tag,A in matrices.items()}
    T = (0,1,q)
    seq = T+tuple(t for t in range(s) if t not in T)
    rng = Random(7303+q)
    for k in range(3,s+1):
        exts = {(T,T,tuple(sorted(seq[:k]))),
                (T,(2,3,4),tuple(sorted(seq[:k]))),
                (T,T,tuple(sorted(seq[::-1][:k])))}
        for _ in range(6):
            exts.add(tuple(tuple(sorted(rng.sample(range(s),a))) for a in (3,3,k)))
        for ext in sorted(exts):
            scalar = {}
            for tag,A in matrices.items():
                get = profiler(q,ext,*geoms[tag])
                for m in range(3,s+1):
                    n = 6+k+m
                    B = (1<<m)-1
                    g = get(B)
                    if q==5 and k==3 and m==3 and ext==(T,T,T):
                        expected = dict(scalar=(194,29164,268135,265725),
                                        split=(213,32878,305497,303711),
                                        Jordan=(214,33124,308839,308313),
                                        irreducible=(215,33130,306711,303663))
                        assert g==expected[tag]
                    w = [(0,)*len(g) for _ in range(s)]
                    if m<s:
                        for j in range(m,s):
                            w[j] = sub(get(B^1^(1<<j)),g)
                        for j in range(1,m):
                            w[j] = sub(w[m],sub(get(B^(1<<m)^(1<<j)),g))
                    g0 = tuple(v-sum(z[i] for z in w[:m]) for i,v in enumerate(g))
                    test = tuple(rng.sample(range(s),m))
                    assert get(mask(test)) == tuple(v+sum(w[j][i] for j in test)
                                                    for i,v in enumerate(g0))
                    tot[q,"slices"] += 1
                    tot[q,"subsets"] += comb(s,m)
                    cuts_n,U = cuts(n)
                    for i,c in enumerate(cuts_n):
                        sg = (-1)**i
                        order = sorted((sg*ev(z,c),j) for j,z in enumerate(w))
                        S = tuple(sorted(j for _,j in order[:m]))
                        z = sg*ev(g0,c)+sum(v for v,_ in order[:m])
                        assert z>0,(q,A,ext,S,c,get(mask(S)))
                        tot[q,"positive minima"] += 1
                        ratio = Fraction(z,U[i])
                        if tag not in worst or ratio<worst[tag][0]:
                            poly = get(mask(S))
                            assert z==sg*ev(poly,c)
                            worst[tag] = ratio,(q,A,ext,S,n,c,poly)
                        if tag=="scalar":
                            scalar[m,i] = z,S
                        else:
                            base,oldS = scalar[m,i]
                            comp[tag,("lower" if z<base else "higher" if z>base else "equal")] += 1
                            rr = Fraction(z,base)
                            if tag not in strongest_reversal or rr<strongest_reversal[tag][0]:
                                assert z==sg*ev(get(mask(S)),c)
                                strongest_reversal[tag] = rr,(q,A,ext,n,c,oldS,S)
                get.cache_clear()
    print("full-pool field",q,{k:v for (p,k),v in tot.items() if p==q},flush=True)
print("matched minima vs scalar",dict(comp))
for tag,(r,rec) in worst.items():
    print("smallest attained / uniform",tag,str(r),rec)
for tag,(r,rec) in strongest_reversal.items():
    print("smallest attained / matched scalar minimum",tag,str(r),rec)
```
