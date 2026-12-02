```python
from itertools import product
from math import gcd, frexp, ldexp, prod
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()

def profiles(q):
    N = q*q + q + 1
    full = (N, N, (q+1)*N)
    heavy = (q+2, q+2, 3*(q+1))
    if q not in (2, 3):
        return {full: "full", heavy: "line plus external point"}
    pts = [(1,a,b) for a,b in product(range(q), repeat=2)]
    pts += [(0,1,b) for b in range(q)] + [(0,0,1)]
    lines = [sum(1 << i for i,v in enumerate(pts)
                 if sum(a*b for a,b in zip(u,v)) % q == 0) for u in pts]
    out = {}
    for mask in range(1 << N):
        n = mask.bit_count()
        if n < 3 or any(mask & L == mask for L in lines):
            continue
        sizes = [(mask & L).bit_count() for L in lines]
        secants = [s for s in sizes if s >= 2]
        out.setdefault((n,len(secants),sum(secants)), hex(mask))
    assert full in out and heavy in out
    return out

class Layer:
    def __init__(self, q, K=32):
        self.q, self.K = q, K
        # Every coefficient of a final Gamma counts a subset of maximal
        # chains. These embed in the full flags of the ambient vector space.
        self.width = prod((q**i-1)//(q-1) for i in range(1,K+1)).bit_length()+1
        self.Z = Z = 1 << self.width
        u = [1,1]
        for j in range(2,K+1):
            u.append(u[-1] - Z*u[-2])
        Q = [(-1)**j*v for j,v in enumerate(u)]
        self.finish = [0] + [(-1)**(m+1)*u[m-1] for m in range(1,K+1)]
        g = [[1]]
        for m in range(1,K+1):
            g.append([1]+[g[m-1][a-1]+q**a*g[m-1][a]
                          for a in range(1,m)]+[1])
        self.g = g
        chains = [(1,), (2,), (3,), (1,2), (1,3), (2,3), (1,2,3)]
        self.G = G = {}
        # Fix both endpoints; the strict nonzero projected flag has
        # prescribed dimensions J and prescribed actual projected subspaces.
        for J in chains:
            e = J[-1]
            row = []
            for t in range(K-2):
                v = -Q[t+e] if len(J)==1 else 0
                for a in range(t):
                    v -= g[t][a]*q**(e*(t-a))*row[a]*Q[t-a]
                if len(J)>1:
                    d = J[-2]
                    prev = G[J[:-1]]
                    for a in range(t+1):
                        v -= g[t][a]*q**(d*(t-a))*prev[a]*Q[t-a+e-d]
                row.append(v)
            G[J] = row

    def matrix(self, profile):
        n,L,I = profile
        counts = (n,L,1,I,n,L,I)
        sums = [[0]*(self.K-2) for _ in range(4)]
        for (J,row),c in zip(self.G.items(),counts):
            e = J[-1]
            for t,v in enumerate(row):
                sums[e][t] += c*v
        rows = []
        for m in range(self.K-2):
            row = [0]*(m+4)
            row[m+3] = 1  # flat still in the old ambient space
            for e in (1,2,3):
                for t in range(m+1):
                    row[m+3-t-e] += (self.g[m][t]*self.q**(e*(m-t))
                                      *sums[e][t])
            rows.append(row)
        return rows

    def unpack(self, v, r):
        d = (r-1)//2
        assert 0 < v < 1 << ((d+1)*self.width)
        a = [(v >> (i*self.width)) & (self.Z-1) for i in range(d+1)]
        while a[-1]==0:
            a.pop()
        assert a[0]>0
        return tuple(a)

def binary_reference(mask):
    # Independent rank-five flag-h computation, materializing actual spans.
    pts = [(1,a,b) for a,b in product(range(2),repeat=2)]
    pts += [(0,1,b) for b in range(2)] + [(0,0,1)]
    columns = [(sum(v[i] << i for i in range(3)) << 2) | w
               for t,v in enumerate(pts) if mask >> t & 1 for w in range(4)]
    spaces = {frozenset([0])}
    for v in columns:
        spaces.update([S | frozenset(x^v for x in S) for S in spaces if v not in S])
    by = [[S for S in spaces if len(S)==1<<j] for j in range(6)]
    f = []
    for D in range(16):
        prev = {by[0][0]:1}
        for j in range(1,5):
            if D >> (j-1) & 1:
                prev = {S:sum(c for U,c in prev.items() if U < S) for S in by[j]}
        f.append(sum(prev.values()))
    def beta(D):
        return sum((-1)**((D^s).bit_count())*f[s] for s in range(16) if s&D==s)
    return (beta(15),beta(14)+beta(13)+beta(11),beta(10))

def sign_at(a, cut):
    p,b = cut  # evaluate at -p/b
    v, den = a[-1], 1
    for c in reversed(a[:-1]):
        den *= b
        v = c*den-p*v
    return (v>0)-(v<0)

def separates(a, cuts):
    d = len(a)-1
    return (len(cuts)==max(0,d-1) and a[0]>0 and a[-1]>0
            and all(sign_at(a,c)==(-1)**i for i,c in enumerate(cuts,1)))

def guided_cuts(a):
    d = len(a)-1
    if d <= 1:
        return ()
    e = (a[0].bit_length()-a[-1].bit_length())//d
    co = [c << (e*i-min(0,e*d)) for i,c in enumerate(a)]
    mx = max(co)
    rr = np.roots([c/mx for c in reversed(co)])
    if any(v.real>=0 for v in rr):
        return None
    mag = sorted(ldexp(-float(v.real),e) for v in rr)
    cuts = []
    for x,y in zip(mag,mag[1:]):
        v = (x+y)/2
        mant,ex = frexp(v)
        k = round(mant*(1<<23))
        p,b = k << max(0,ex-23), 1 << max(0,23-ex)
        g = gcd(p,b)
        cuts.append((p//g,b//g))
    if any(p*d >= b*c for (p,b),(c,d) in zip(cuts,cuts[1:])):
        return None
    return tuple(cuts)

def sturm(a):
    z = sp.Symbol("z")
    P = sp.Poly.from_list(list(reversed(a)),z,domain=sp.ZZ).sqf_part()
    P = P.primitive()[1]
    seq = [P]
    if P.degree():
        seq.append(P.diff().primitive()[1])
    while len(seq)>1 and seq[-1].degree():
        f,g = seq[-2:]
        rem = f.prem(g)
        if rem.is_zero:
            break
        factor = -1 if g.LC()>0 or (f.degree()-g.degree()+1)%2==0 else 1
        seq.append((factor*rem).primitive()[1])
    def variations(s):
        nz = [int(sp.sign(v)) for v in s if v]
        return sum(x!=y for x,y in zip(nz,nz[1:]))
    left = variations([f.LC()*(-1)**f.degree() for f in seq])
    right = variations([f.TC() for f in seq])
    return int(P.degree()), left, right

class Found(Exception):
    pass

def scan(q):
    ps = profiles(q)
    P = sorted(ps)
    N = q*q+q+1
    full = (N,N,(q+1)*N)
    heavy = (q+2,q+2,3*(q+1))
    op = Layer(q)
    mat = {p:op.matrix(p) for p in P}
    print("q",q,"profiles",len(P), "representatives" if q<=3 else "",
          ps if q<=3 else "",flush=True)
    prev = {():op.finish}
    cache = {}
    total = strict = fallback = 0
    best5 = {}
    lens = []
    for l in range(1,11):
        words = {tuple((a,b)[i%2] for i in range(l)) for a in P for b in P}
        words.update((full,)*j+(a,)+(full,)*(l-1-j) for a in P for j in range(l))
        now = {}
        for word in sorted(words):
            if monotonic()-start > 265:
                print("TIME LIMIT before",q,l,word, "completed lengths",lens,
                      "checked seed/word pairs",total,flush=True)
                return False
            v = prev[word[1:]]
            h = [sum(x*y for x,y in zip(row,v))
                 for row in mat[word[0]][:len(v)-3]]
            now[word] = h
            top = 3*l
            # ambient dimension 0; and ambient dimension 2 with p points.
            # For p>=2 the unique rank-two flat has normalized F=(p-1)+z.
            seeds = [("0D",top,h[0])]
            sizes = range(q+2) if q<=3 else sorted({0,1,2,q+1})
            for p in sizes:
                w = h[2]+p*h[1]+((p-1+op.Z)*h[0] if p>=2 else 0)
                seeds.append((p,top+2,w))
            for seed,r,w in seeds:
                a = op.unpack(w,r)
                if l==1 and seed=="0D":
                    n,L,I=word[0]
                    assert a==(I-n-L+1,L-1)
                if q==2 and l==1 and seed==0:
                    assert a==binary_reference(int(ps[word[0]],16))
                if r==5:
                    J = Fraction(4*a[0]*a[2],a[1]**2)
                    key = "empty" if seed==0 else "nonempty"
                    if key not in best5 or J>best5[key][0]:
                        best5[key]=(J,word[0],seed,a)
                key = (r,len(a))
                bucket = cache.setdefault(key,[])
                if any(separates(a,c) for c in bucket):
                    strict += 1
                else:
                    cuts = guided_cuts(a)
                    if cuts is not None and separates(a,cuts):
                        bucket.insert(0,cuts)
                        del bucket[6:]
                        strict += 1
                    else:
                        d,L,R = sturm(a)
                        fallback += 1
                        if L-R != d:
                            print("FAIL q, seed, word =",q,seed,word,
                                  "representatives",[ps[p] for p in word],
                                  "Gamma ascending",a,"squarefree degree, V(-inf), V(0)",
                                  (d,L,R),flush=True)
                            raise Found
                total += 1
                if q==2 and seed==0 and word==(heavy,full,heavy):
                    print("sample rank 11 heavy/full/heavy Gamma",a,flush=True)
        lens.append(len(words))
        prev = now
        if l==1:
            print("rank 5 maxima (J,profile,seed,Gamma)",best5,flush=True)
        if l in (5,10):
            print("q",q,"length",l,"words by length",lens,"seed/word tests",total,
                  "strict certificates",strict,"Sturm certificates",fallback,
                  "elapsed",round(monotonic()-start,1),flush=True)
    return True

try:
    for q in (2,3,5,7,11,16,31,4,8,64):
        if not scan(q):
            break
except Found:
    pass
```
