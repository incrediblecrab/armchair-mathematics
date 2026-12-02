```python
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
bits = (1, 2, 4, 8)
ids = [tuple(i for i in range(4) if m & (1 << i)) for m in range(16)]
subs = [tuple(sum(1 << i for j, i in enumerate(I) if m & (1 << j))
              for m in range(1 << len(I))) for I in ids]
V = tuple(0 if not m else 2 if len(ids[m]) == 1 else
          3 if len(ids[m]) == 2 and m != 12 else 4 for m in range(16))
covers = (1, 2, 4, 8, 5, 9, 6, 10, 7, 11, 15)
gens = (V, tuple(min(3, len(I)) for I in ids),
        tuple(min(2, len(ids[13 & m])) for m in range(16)),
        tuple(min(2, len(ids[14 & m])) for m in range(16))) + tuple(
        tuple(int(bool(s & m)) for m in range(16)) for s in covers)
wt = tuple(g[15] for g in gens)

def gap(f):
    return sum(f[m] for m in (1,2,12,7,11))-sum(f[m] for m in (3,5,9,6,10))

def coordinates(f):
    w = [0]*16
    for s in range(1,16):
        w[s] = f[15]-f[15^s]-sum(w[k] for k in subs[s][:-1])
    p, A, B = w[3], -w[13], -w[14]
    g = A+B-p-w[12]
    return (g,p,A-p-g,B-p-g,w[1],w[2],w[4],w[8],w[5]-A,w[9]-A,
            w[6]-B,w[10]-B,w[7]+p,w[11]+p,w[15]-p-g)

# Verify the cone parametrization as LINEAR FORMS, not just on examples.
basis = [tuple(int(m == j) for m in range(16)) for j in range(1,16)]
edges = [(s,s|b) for s in range(16) for b in bits if not s&b]
sq = [(s,s|a,s|b,s|a|b) for s in range(16)
      for a,b in combinations(bits,2) if not s&(a|b)]
forms = {tuple(f[t]-f[s] for f in basis) for s,t in edges}
forms.update(tuple(f[a]+f[b]-f[s]-f[t] for f in basis) for s,a,b,t in sq)
assert tuple(coordinates(f)[0] for f in basis) == tuple(gap(f) for f in basis)
assert all(tuple(coordinates(f)[i] for f in basis) in forms for i in range(1,15))
for i,f in enumerate(gens):
    assert coordinates(f) == tuple(int(i==j) for j in range(15))
    assert all(f[t]>=f[s] for s,t in edges)
    assert all(f[a]+f[b]>=f[s]+f[t] for s,a,b,t in sq)
print("Cone certificate: unimodular inverse; gap is first coordinate;"
      " all 14 other coordinates are elemental inequalities.", flush=True)

perms = []
for a,b in product(range(2),repeat=2):
    p = (1<<a,1<<(1-a),1<<(2+b),1<<(3-b))
    perms.append((0,1,2+a,3-a)+tuple(
        4+covers.index(sum(p[i] for i in ids[s])) for s in covers))

def orbit(z):
    return {tuple(z[j] for j in p) for p in perms}

def build(z):
    nz = [(v,g) for v,g in zip(z,gens) if v]
    return tuple(sum(v*g[m] for v,g in nz) for m in range(16))

def weighted(L, J):
    if not J:
        if L == 0:
            yield ()
        return
    k = J[0]
    for v in range(L//wt[k]+1):
        for tail in weighted(L-v*wt[k],J[1:]):
            yield (v,)+tail

def distinct_proper_triples(r):
    # The four losses f(E)-f(E\i) are exactly the four singleton
    # coverage coefficients. Choose them positive and pairwise distinct.
    other = (0,1,2,3,8,9,10,11,12,13,14)
    for private in combinations(range(1,r-3),4):
        L = r-4-sum(private)
        if L < 0:
            continue
        for C in weighted(L,other):
            z = [0]*15
            for i,v in zip(other,C):
                z[i] = v
            z[0] += 1
            for pair in combinations(private,2):
                z[4:8] = pair+tuple(v for v in private if v not in pair)
                f = build(z)
                assert sorted(r-f[15^b] for b in bits) == list(private)
                assert len(orbit(tuple(z))) == 4
                yield f,4

def high_gap(r,gmin):
    for C in weighted(r-4*gmin,tuple(range(15))):
        z = (C[0]+gmin,)+C[1:]
        O = orbit(z)
        if z == min(O):
            f = build(z)
            assert gap(f) >= gmin
            yield f,len(O)

def surviving(f):
    out = []
    for k in bits:
        I = [a for a in bits if a!=k]
        pairs = tuple(a|b for a,b in combinations(I,2)
                      if f[k|a|b]<f[15] and f[k|a|b]+f[k]<f[k|a]+f[k|b])
        if len(pairs)>=2 and all(f[k|a]>f[k] for a in I):
            out.append((k,pairs))
    return out

@lru_cache(maxsize=256)
def coords(shape):
    a = np.indices(shape,dtype=np.int16).reshape(len(shape),-1)
    return a, tuple((s,a[list(ids[s])].sum(axis=0))
                    for s in range(1<<len(shape)) if len(ids[s])>=2)

@lru_cache(maxsize=2048)
def admissible(p):
    M = len(p)-1
    shape = tuple(p[1<<i] for i in ids[M])
    if not min(shape):
        return None
    a,sums = coords(shape)
    ok = np.ones(a.shape[1],dtype=bool)
    for s,w in sums:
        ok &= w<p[s]
    t = a[:,ok]
    deg = t.sum(axis=0)
    return (tuple(t),deg,int(deg.max())) if deg.size else None

@lru_cache(None)
def translation(c):
    return np.array([[comb(c,j-i) if i<=j else 0 for j in range(c)]
                     for i in range(c)],dtype=object)

def restrict(p,K,D):
    return tuple(p[K|m]-p[K] for m in subs[D])

sep = {
    14: ('1/512','1/64','1/16','1/4','1'),
    15: ('1/512','1/64','1/16','1/4','1','2'),
    16: ('1/512','1/64','1/16','1/8','1/2','1'),
    17: ('1/1024','1/128','1/32','1/8','1/4','1','2'),
    18: ('1/4096','1/256','1/64','1/16','1/4','1/2','2')
}

def engine(r):
    d = (r-1)//2
    sh = 4+4*r+r*(8*r).bit_length()
    B = 1<<sh
    u = [1,1]
    for k in range(2,r+1):
        u.append(u[-1]-B*u[-2])
    signed = [(-1)**(k+1)*v for k,v in enumerate(u)]
    end = [0]+[(-1)**(k+1)*u[k-1] for k in range(1,r+1)]
    tests = [(1,)+(0,)*d]
    for j,q in enumerate(map(Fraction,sep[r]),1):
        tests.append(tuple((-1)**j*(-q.numerator)**i*q.denominator**(d-i)
                           for i in range(d+1)))
    tests.append((0,)*d+(1,))

    @lru_cache(maxsize=1536)
    def lower(p,j):
        return raw(p,j,False)

    @lru_cache(maxsize=1536)
    def slab(p,h,j,top,mx):
        sc = end if top else signed
        vals = []
        for k in range(mx+1):
            a = np.zeros(lower(p,k).shape,dtype=object)
            for v in range(j+1):
                delta = h-p[-1]-k-v
                assert delta>0
                a += sc[delta]*comb(j,v)*lower(p,k+v)
            vals.append(a)
        return np.stack(vals,axis=-1)

    def raw(p,j,top):
        M = len(p)-1
        h = p[-1]+j
        shape = tuple(p[1<<i] for i in ids[M])
        if not h:
            return np.ones(shape,dtype=object)
        out = np.zeros(shape,dtype=object)
        for v in range(j):
            out += comb(j,v)*signed[j-v]*lower(p,v)
        for K in range(M):
            D = M^K
            geom = admissible(restrict(p,K,D))
            if geom is None:
                continue
            t,deg,mx = geom
            view = out.transpose(ids[K]+ids[D])
            view[(slice(None),)*len(ids[K])+t] += slab(
                restrict(p,0,K),h,j,top,mx)[...,deg]
        return out

    def unpack(v):
        assert isinstance(v,(int,np.integer))
        v = int(v)
        g = []
        for _ in range(d+1):
            z = ((v+(B>>1))&(B-1))-(B>>1)
            g.append(z)
            v = (v-z)>>sh
        assert not v
        return tuple(g)

    @lru_cache(maxsize=65536)
    def flag(v):
        g = unpack(v)
        m = min(sum(a*b for a,b in zip(w,g)) for w in tests)
        return (m>0)-(m<0)

    def check(f):
        A = raw(f,0,True)
        for i,b in enumerate(bits):
            A = np.moveaxis(np.tensordot(translation(f[b]),A,axes=(1,i)),0,i)
        g = unpack(A.flat[0])
        if flag(A.flat[0])!=1:
            return g,A,(0,)*4
        miss = next((v for v in set(A.flat) if v and flag(v)<0),None)
        if miss is not None:
            return g,A,tuple(map(int,np.argwhere(A==miss)[0]))
        return g,None,None

    def clear():
        lower.cache_clear()
        slab.cache_clear()
        flag.cache_clear()
    return check,unpack,clear

def sturm(g,r):
    h = [sum(z*comb(r-1-2*j,i-j) for j,z in enumerate(g)
             if 0<=i-j<=r-1-2*j) for i in range(r)]
    x = sp.Symbol('x')
    H = sp.Poly.from_list(h[::-1],x,domain=sp.QQ)
    cert = []
    def var(seq):
        s = [bool(v>0) for v in seq if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    for p,m in H.sqf_list()[1]:
        assert p.eval(0)
        S = p.sturm()
        cert.append((p.degree(),m,var([(-1)**t.degree()*t.LC() for t in S]),
                     var([t.eval(0) for t in S])))
    return h,cert,sum(m*(a-b) for _,m,a,b in cert)

for r in (14,15,16,17,18):
    check,unpack,clear = engine(r)
    gmin = (r-6+3)//4
    for label,stream in [('all four triple capacities distinct and proper',distinct_proper_triples(r)),
                         (f'all gaps >= {gmin}',high_gap(r,gmin))]:
        good = labelled = overlap = misses = 0
        for f,w in stream:
            if monotonic()-start>263:
                print("PARTIAL",r,label,"passed classes/labelled",good,labelled,
                      "misses",misses,flush=True)
                raise SystemExit
            g,A,ix = check(f)
            wit = surviving(f)
            if label.startswith("all four"):
                assert {4,8} <= {k for k,p in wit}
                if r==14 and good==misses==0:
                    h,cert,count = sturm(g,r)
                    print("fully asymmetric example mask order",f,"n",tuple(f[b] for b in bits),
                          "witnesses",wit,"G",g,"H",h,
                          "Sturm (factor degree,m,V(-inf),V(0))",cert,flush=True)
                    assert count==r-1
            if ix is None:
                good += 1
                labelled += w
                overlap += bool(wit)
            else:
                misses += 1
                if misses==1:
                    print("first separator miss",r,label,f,ix,unpack(A[ix]),flush=True)
                for delta in {(0,)*4, ix, tuple(256 if e else 0 for e in ix)}:
                    v = [0]*len(g)
                    for e in np.ndindex(A.shape):
                        if A[e] and all(i<=j for i,j in zip(e,delta)):
                            n = prod(comb(j,i) for i,j in zip(e,delta))
                            for k,z in enumerate(unpack(A[e])):
                                v[k] += n*z
                    h,cert,count = sturm(v,r)
                    if count<r-1:
                        print("COUNTEREXAMPLE f in mask order",f,"n",tuple(
                            f[b]+j for b,j in zip(bits,delta)),"G",v,"H",h,"Sturm",cert,flush=True)
                        raise SystemExit
        print("COMPLETE",r,label,"passed classes/labelled",good,labelled,
              "passed overlap classes",overlap,"misses",misses,
              "elapsed",round(monotonic()-start,1),flush=True)
    clear()
```
