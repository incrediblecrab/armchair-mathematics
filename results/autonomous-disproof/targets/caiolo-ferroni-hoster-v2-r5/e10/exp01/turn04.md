```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb, factorial, prod
import numpy as np
import sympy as sp

# A minor of a multipath graph has at most two vertices of degree >=3.
# Encode it by those branch vertices and its maximal paths. Piece types:
# 0 free path, 1 free cycle (sizes in vertices), 2/3 arm at branch 0/1,
# 4/5 petal at branch 0/1, 6 link between branches (lengths in edges).
def graph(k, pieces):
    a = [0]*k
    def fresh(v):
        i = len(a)
        a.extend([0]*v)
        return list(range(i, i+v))
    for typ, l in pieces:
        if typ == 0:
            walk = fresh(l)
        elif typ == 1:
            walk = fresh(l)
            walk.append(walk[0])
        elif typ <= 3:
            walk = [typ-2] + fresh(l)
        else:
            u, v = (0,1) if typ == 6 else (typ-4,typ-4)
            walk = [u] + fresh(l-1) + [v]
        for u,v in zip(walk,walk[1:]):
            assert u != v
            a[u] |= 1<<v
            a[v] |= 1<<u
    return tuple(a)

def shape(a):
    n = len(a)
    roots = [i for i,b in enumerate(a) if b.bit_count() >= 3]
    assert len(roots) <= 2
    rid = {v:i for i,v in enumerate(roots)}
    rem, seen, pieces = list(a), set(roots), []
    for u in roots:
        while rem[u]:
            v, l = u, 0
            while True:
                w = (rem[v] & -rem[v]).bit_length()-1
                rem[v] ^= 1<<w
                rem[w] ^= 1<<v
                seen.add(w)
                v, l = w, l+1
                if v in rid or not rem[v]:
                    break
            typ = (4+rid[u] if u==v else 6) if v in rid else 2+rid[u]
            pieces.append((typ,l))
    for u in range(n):
        if u in seen:
            continue
        stack, cycle, nv = [u], True, 0
        seen.add(u)
        while stack:
            v = stack.pop()
            nv += 1
            b = a[v]
            cycle &= b.bit_count()==2
            while b:
                z = b & -b
                b -= z
                w = z.bit_length()-1
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        pieces.append((int(cycle),nv))
    p = tuple(sorted(pieces))
    if len(roots)==2:
        p = min(p, tuple(sorted((u^1 if 2<=u<=5 else u,l) for u,l in p)))
    return len(roots),p

@cache
def normal(k,p):
    return shape(graph(k,p))

@cache
def size(sig):
    return sig[0] + sum(l-int(u>=4) for u,l in sig[1])

@cache
def deck(sig):
    # All induced subgraphs, with subset multiplicities. Each proper subset
    # arises once per missing vertex in the sum of the one-vertex decks.
    a = graph(*sig)
    n = len(a)
    dels = Counter()
    for i in range(n):
        lo = (1<<i)-1
        b = tuple((v&lo) | ((v>>(i+1))<<i) for j,v in enumerate(a) if j!=i)
        dels[shape(b)] += 1
    cnt = Counter()
    for q,c in dels.items():
        for sub,v in deck(q):
            cnt[sub] += c*v
    for sub in cnt:
        z = n-size(sub)
        assert cnt[sub]%z == 0
        cnt[sub] //= z
    cnt[sig] = 1
    assert sum(cnt.values()) == 1<<n
    return tuple(cnt.items())

def options(typ,l,merge):
    if typ==0:
        return [(0,(0,h+1),comb(l-1,h)) for h in range(l)]
    if typ==1:
        return [(0,(0,1),1)] + [(0,(int(h>2),h),comb(l,h)) for h in range(2,l+1)]
    if typ<=3:
        u = 2 if merge else typ
        return [(0,None,1)] + [(0,(u,h),comb(l,h)) for h in range(1,l+1)]
    if typ<=5 or merge:
        u = 4 if merge else typ
        return [(int(typ==6),None,1)] + [
            (0,(u-2,1) if h==2 else (u,h),comb(l,h)) for h in range(2,l+1)]
    return [(0,(6,h),comb(l,h)) for h in range(1,l+1)]

def partitions(sig):
    # Contract an ordinary graphic flat on the retained vertices. With
    # merged branches some entire link must be contracted; a single surviving
    # edge of any resulting closed walk would be a loop and is not allowed.
    k,p = sig
    cnt = Counter()
    for merge in range(1 + int(k==2 and any(u==6 for u,l in p))):
        states = {(0,()):1}
        for typ,l in p:
            out = defaultdict(int)
            opts = options(typ,l,merge)
            for (hit,items),c in states.items():
                for h,item,f in opts:
                    z = items
                    if item and not (item==(6,1) and item in items):
                        z = tuple(sorted((*items,item)))
                    out[hit|h,z] += c*f
            states = out
        for (hit,items),c in states.items():
            if hit==merge:
                cnt[normal(k-merge,items)] += c
    assert cnt.pop(sig)==1
    assert all(size(q)<size(sig) for q in cnt)
    return cnt

# Exact Kronecker evaluation. Ignoring phases, chains are chains of the
# partition lattice on n+1 points (the extra point marks the zero set).
# The absolute coefficient sum of the chain expansion of B^{-1}Z is at most
# 2^n * 2^n * (n+1)! n! / 2^n. Thus signed base-X decoding is unambiguous.
K, stride = 96, 13
X = 1<<K
assert 2**12 * factorial(13)*factorial(12) < X//2
kernel = [(-1)**(d+1)*sum(X**j for j in range(d+1)) for d in range(13)]

@cache
def proper_groups(sig):
    g = defaultdict(int)
    for q,c in partitions(sig).items():
        g[size(q)] += c*H(q)
    return tuple(g.items())

@cache
def H(sig):
    n = size(sig)
    if not n:
        return 1
    g = [0]*n
    for sub,c in deck(sig):
        s = size(sub)
        if s<n:
            g[s] += c*H(sub)
        for k,v in proper_groups(sub):
            # s live fine vertices retained in k coarse blocks: m^(s-k).
            g[k] += (c*v) << (K*stride*(s-k))
    return (-X)**n + sum(kernel[n-k]*v for k,v in enumerate(g))

def gamma_rows(sig):
    n = size(sig)
    v = H(sig)
    rows = []
    for e in range(n):
        h = []
        for j in range(stride):
            a = (v+X//2)%X-X//2
            v = (v-a)//X
            h.append(a)
        assert not any(h[n:]) and h[:n]==h[:n][::-1]
        g = []
        for j in range((n-1)//2+1):
            g.append(h[j]-sum(b*comb(n-1-2*i,j-i) for i,b in enumerate(g)))
        rows.append(tuple(g))
    assert v==0
    return tuple(rows)

def parts(n,lo=1):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for rest in parts(n-i,i):
            yield (i,)+rest

def chromatic(ls,q):
    u = [((q-1)**l + (q-1)*(-1)**l)/q for l in ls]
    v = [((q-1)**l - (-1)**l)/q for l in ls]
    return q*prod(u)+q*(q-1)*prod(v)

def eval_at(p,z):
    a,b = z.numerator,z.denominator
    d = len(p)-1
    return sum(c*a**i*b**(d-i) for i,c in enumerate(p))

def common_cuts(polys):
    polys = set(polys)
    d = len(next(iter(polys)))-1
    if not all(p[0]>0 and p[-1]>0 for p in polys):
        return None
    if d<=1:
        return ()
    # Numerical roots propose separators ONLY; every accepted certificate
    # is subsequently checked strictly on every row by integer arithmetic.
    rr = [np.roots(p[::-1]) for p in polys]
    if any(max(abs(r.imag))>1.e-7 for r in rr):
        return None
    rr = np.array([sorted(r.real) for r in rr])
    cuts = []
    for j in range(d-1):
        lo,hi = rr[:,j].max(),rr[:,j+1].min()
        if lo>=hi:
            return None
        found = False
        for den in range(1,2049):
            a = int(np.ceil(lo*den))
            b = int(np.floor(hi*den))
            if a>b:
                continue
            z = Fraction(b,den)
            if all((-1)**(d-1-j)*eval_at(p,z)>0 for p in polys):
                cuts.append(z)
                found = True
                break
        if not found:
            return None
    assert cuts==sorted(cuts) and all(z<0 for z in cuts)
    return tuple(cuts)

def shifted(rows):
    return tuple(tuple(sum(comb(i,j)*rows[i][a] for i in range(j,len(rows)))
                       for a in range(len(rows[0]))) for j in range(len(rows)))

sym = sp.Symbol("t")
def sturm(g):
    f = sp.Poly.from_list(g[::-1],sym,domain=sp.QQ)
    sf = f.sqf_part()
    seq = sf.sturm()
    def V(ss):
        ss = [s for s in ss if s]
        return sum(a!=b for a,b in zip(ss,ss[1:]))
    return (sf.degree(),V([(-1)**q.degree()*sp.sign(q.LC()) for q in seq]),
            V([sp.sign(q.eval(0)) for q in seq]))

for n in range(4,13):
    cases = {}
    base = Counter()
    for u in parts(n-2):
        for direct in (0,1):
            ls = (1,)*direct + tuple(i+1 for i in u)
            if len(ls)<3:
                continue
            sig = normal(2,tuple((6,l) for l in ls))
            assert size(sig)==n
            rows = gamma_rows(sig)
            cases[ls] = rows
            # Constant-in-t polynomial: independent characteristic-polynomial
            # check chi_M(q)=m^n P_D((q-1)/m), at n distinct positive m.
            for m in range(1,n+1):
                assert sum(r[0]*m**e for e,r in enumerate(rows)) == (
                    (-m)**n * chromatic(ls,Fraction(-1,m)))
            assert rows[-1][0]==prod(ls)-prod(l-1 for l in ls)
            g1 = tuple(map(sum,zip(*rows)))
            base[sturm(g1)] += 1
            if ls==(2,4,7):
                print("theta (2,4,7) m=1 gamma, limit gamma:",g1,rows[-1],flush=True)
                assert rows[-1]==(38,59015,3404633,31921350,62954076,20339704)
    cert = common_cuts(r for rows in cases.values() for r in rows)
    method = "m"
    if cert is None:
        method = "m-1"
        cert = common_cuts(r for rows in cases.values() for r in shifted(rows))
    print("n",n,"graphs",len(cases),"m=1 Sturm",dict(base),"all-graph cuts",method,
          None if cert is None else tuple(map(str,cert)),flush=True)
    if cert is None:
        failed = []
        methods = Counter()
        for ls,rows in cases.items():
            cuts = common_cuts(rows)
            basis = "m"
            if cuts is None:
                basis = "m-1"
                cuts = common_cuts(shifted(rows))
            if cuts is None:
                failed.append(ls)
            else:
                methods[basis,tuple(map(str,cuts))] += 1
        print("individual cut sets",dict(methods),"unresolved",failed,flush=True)
print("distinct minor shapes",H.cache_info().currsize)
```
