```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod
from functools import lru_cache
import numpy as np
from sympy import Matrix, divisors, factorint, totient

# Finish the interrupted Suzuki sweep without allocating one entry per class.
def sz_table(q):
    r = isqrt(2*q)
    N = q*q*(q*q+1)*(q-1)
    tab = {1:(1,1), 2:(1,N//(q*q)), 4:(2,N//(2*q))}
    for t,a in ((q-1,2),(q-r+1,4),(q+r+1,4)):
        for d in divisors(t):
            if d != 1:
                f = int(totient(d))
                assert f%a == 0 and d not in tab
                tab[int(d)] = (f//a, N//t)
    assert sum(m*s for m,s in tab.values()) == N
    return N,tab

for e in (3,5,7,9,11,13,15,21,25,27,33,45):
    q = 2**e
    N,T = sz_table(q)
    r = isqrt(2*q)
    cases = [("Borel",{1,2,4}|set(divisors(q-1)))]
    for t,a in ((q-1,2),(q-r+1,4),(q+r+1,4)):
        cases.append(("torus normalizer",set(divisors(t))|set(divisors(a))))
    for p in factorint(e):
        q0 = 2**(e//p)
        h,small = sz_table(q0)
        assert gcd(q-1,h)==q0-1
        cases.append(("subfield",set(small)))
    results = []
    for name,hit in cases:
        assert hit<=T.keys()
        D = sum(m*s for d,(m,s) in T.items() if d not in hit)
        results.append((Fraction(D,N),name))
    assert min(results)[0]>=Fraction(3,7)
    print("Suzuki exponent",e,"actions",len(results),"exact minimum",min(results),flush=True)

# Generate split semisimple class tables without enumerating W(E7) or W(E8).
# Each alcove wA+t inside qA gives one fixed point (qI-w)^(-1)t of the
# q-power map modulo the affine Weyl group. Coordinates use simple coroots.
def components(A):
    left = set(range(len(A)))
    parts = []
    while left:
        c = [min(left)]
        left.remove(c[0])
        for i in c:
            for j in sorted(left):
                if A[i,j]==-1:
                    left.remove(j)
                    c.append(j)
        parts.append(sorted(c))
    return parts

def rational(v):
    den = lcm(*(int(z.q) for z in v))
    return den,tuple(int(den*z) for z in v)

@lru_cache(None)
def rootdata(key):
    A = np.array(key,dtype=np.int64)
    r = len(A)
    E = np.eye(r,dtype=np.int64)
    roots = [tuple(x) for x in E]
    seen = set(roots)
    for x in roots:
        a = A@x
        for i in range(r):
            y = list(x)
            y[i] -= a[i]
            z = tuple(y)
            if z not in seen:
                seen.add(z)
                roots.append(z)
    pos = np.array([x for x in roots if min(x)>=0],dtype=np.int64)
    theta = pos[np.argmax(pos.sum(axis=1))]
    return A,E,pos,theta

def key(A):
    return tuple(tuple(map(int,x)) for x in A)

@lru_cache(None)
def fixed_classes(K,q):
    A,E,pos,theta = rootdata(K)
    r = len(A)
    u,c = rational(Matrix(A).inv()*Matrix.ones(r,1))
    c = np.array(c,dtype=np.int64)
    scale = u*(1+int(sum(theta)))
    simples = list(E)+[-theta]
    refl = [E-np.outer(b,b@A) for b in simples]
    queue = [(c,E)]
    seen = {tuple(c)}
    out = {}
    for y,M in queue:
        v = y-M@c
        assert np.all(v%scale==0)
        d,x = rational(Matrix(q*E-M).inv()*Matrix(v//scale))
        a = A@x
        assert min(a)>=0 and theta@a<=d
        assert (d,x) not in out
        out[d,x] = M
        for b,S in zip(simples,refl):
            z = y-u*(M@b)
            k = tuple(z)
            if k not in seen:
                az = A@z
                if min(az)>0 and theta@az<q*scale:
                    seen.add(k)
                    queue.append((z,M@S))
    assert len(out)==q**r
    return out

def canonical(K,d,x):
    A,E,pos,theta = rootdata(K)
    v = np.array(x,dtype=np.int64)
    while True:
        a = A@v
        neg = np.flatnonzero(a<0)
        if len(neg):
            i = neg[0]
            v[i] -= a[i]
        else:
            k = theta@a-d
            if k<=0:
                return d,tuple(map(int,v))
            v -= k*theta

def cycle_lengths(p,domain):
    rem = set(domain)
    ans = []
    while rem:
        j = next(iter(rem))
        n = 0
        while j in rem:
            rem.remove(j)
            j = p[j]
            n += 1
        ans.append(n)
    return ans

def pprime(A,q,twist):
    r = len(A)
    deg = [int(np.sum(row==-1)) for row in A]
    if max(deg,default=0)<=2:
        assert twist in (1,2)
        return prod(q**i-(-1 if twist==2 and i%2 else 1) for i in range(2,r+2))
    t = deg.index(3)
    if sum(A[t,i]==-1 and deg[i]==1 for i in range(r))>=2:
        if twist==3:
            assert r==4
            return (q**2-1)*(q**6-1)*(q**8+q**4+1)
        assert twist in (1,2)
        return (q**r-(1 if twist==1 else -1))*prod(q**i-1 for i in range(2,2*r-1,2))
    ds = {6:(2,5,6,8,9,12),7:(2,6,8,10,12,14,18),8:(2,8,12,14,18,20,24,30)}[r]
    assert twist==1 or (r==6 and twist==2)
    return prod(q**i-(-1 if twist==2 and i%2 else 1) for i in ds)

def block_mass(K,q,d,x,M):
    A,E,pos,theta = rootdata(K)
    cp = pos[(pos@A@x)%d==0]
    # Choose the ambient-positive simple roots of the connected centralizer.
    sums = {tuple(a+b) for j,a in enumerate(cp) for b in cp[j+1:]}
    B = np.array([b for b in cp if tuple(b) not in sums],dtype=np.int64)
    F = M.copy()
    if not len(B):
        return Fraction(1,int(Matrix(q*E-F).det()))
    while True:
        images = B@F.T
        neg = np.flatnonzero(images.sum(axis=1)<0)
        if not len(neg):
            break
        j = neg[0]
        F -= np.outer(images[j],B[j]@A)
    ix = {tuple(b):i for i,b in enumerate(B)}
    perm = [ix[tuple(y)] for y in B@F.T]
    determinant = int(Matrix(q*E-F).det())
    ssdet = prod(q**i-1 for i in cycle_lengths(perm,range(len(B))))
    assert determinant%ssdet==0
    denominator = determinant//ssdet
    diagram = B@A@B.T
    comps = components(diagram)
    left = set(map(tuple,comps))
    while left:
        c = min(left)
        t = c
        orbit = 0
        while t in left:
            left.remove(t)
            t = tuple(sorted(perm[j] for j in t))
            orbit += 1
        assert t==c
        pi = {}
        for j in c:
            b = j
            for _ in range(orbit):
                b = perm[b]
            pi[j] = b
        twist = lcm(*cycle_lengths(pi,c))
        denominator *= pprime(diagram[np.ix_(c,c)],q**orbit,twist)
    # |C_unip| / |C| = q^(number of positive centralizer roots) / |C|_{p'}.
    return Fraction(q**len(cp),denominator)

for r in (6,7,8):
    q = 2
    A = 2*np.eye(r,dtype=np.int64)
    for i,j in [(i,i+1) for i in range(r-2)]+[(2,r-1)]:
        A[i,j] = A[j,i] = -1
    K = key(A)
    _,_,pos,_ = rootdata(K)
    N = q**len(pos)*pprime(A,q,1)
    mass = {k:block_mass(K,q,*k,M) for k,M in fixed_classes(K,q).items()}
    assert sum(mass.values())==1 and all((v*N).denominator==1 for v in mass.values())
    sizes = {k:int(v*N) for k,v in mass.items()}
    ambient = defaultdict(list)
    for (d,x),sz in sizes.items():
        ambient[d].append(sz)
    print("E%d(2)"%r,"semisimple blocks",len(mass),"certified total",sum(sizes.values()),flush=True)
    for omit in range(r):
        J = [i for i in range(r) if i!=omit]
        sub = A[np.ix_(J,J)]
        factors = []
        H = 1
        subrankpos = 0
        for c in components(sub):
            B = sub[np.ix_(c,c)]
            Kc = key(B)
            npos = len(rootdata(Kc)[2])
            H *= q**npos*pprime(B,q,1)
            subrankpos += npos
            factors.append(([J[i] for i in c],fixed_classes(Kc,q)))
        H *= q**(len(pos)-subrankpos)
        assert N%H==0
        # F2^* is trivial, so the rational Levi equals its derived group.
        hits = set()
        counts = Counter()
        for vals in product(*(f for _,f in factors)):
            d = lcm(*(e for e,_ in vals))
            x = [0]*r
            for (inds,_),(e,y) in zip(factors,vals):
                for i,b in zip(inds,y):
                    x[i] = (d//e)*b
            assert gcd(d,*x)==1
            k = canonical(K,d,x)
            assert k in mass
            hits.add(k)
            counts[d] += 1
        assert sum(counts.values())==2**(r-1)
        L = sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in ambient.items())
        D = sum(sz for k,sz in sizes.items() if k not in hits)
        assert L<=D
        if r==6 and omit==0:
            assert Fraction(D,N)==Fraction(109708076,272449359)
        print("E%d(2)"%r,"omit",omit,"degree",N//H,"sieve",Fraction(L,N),
              "D",D,"delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
        if 325*D<89*N:
            print("STRICT HIT missed semisimple blocks (order,alcove coordinate,size)",
                  [(d,x,sz) for (d,x),sz in sizes.items() if (d,x) not in hits],flush=True)
```
