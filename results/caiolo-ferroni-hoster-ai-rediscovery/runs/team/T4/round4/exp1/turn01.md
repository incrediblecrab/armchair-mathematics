```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

# Label (u,v) by 3u+v. Use row-major matrices acting on column vectors.
points = list(product(range(3), repeat=2))
GL = [g for g in product(range(3), repeat=4) if (g[0]*g[3]-g[1]*g[2]) % 3]
def perm(g, u=0, v=0):
    a,b,c,d = g
    return tuple(3*((a*x+b*y+u)%3)+(c*x+d*y+v)%3 for x,y in points)
def image(A, p):
    return tuple(sorted(p[x] for x in A))

lin = {g:perm(g) for g in GL}
translations = [perm((1,0,0,1),u,v) for u,v in points]
aff = [perm(g,u,v) for g in GL for u,v in points]
@lru_cache(None)
def transcanon(A):
    return min(image(A,p) for p in translations)

patches = []
for k in (4,5,6):
    unseen = set(combinations(range(9),k))
    sizes = []
    while unseen:
        A = min(unseen)
        orbit = {image(A,p) for p in aff}
        unseen -= orbit
        patches.append(A)
        sizes.append(len(orbit))
    print("patches",k,"orbit sizes",sizes,flush=True)

normals = [v for v in product(range(3),repeat=4) if next((a for a in v if a),0)==1]
@lru_cache(None)
def masks(n):
    return (np.arange(1<<n,dtype=np.int32),
            np.array([s.bit_count() for s in range(1<<n)],dtype=np.int16))

def geometry(A,C):
    V = [(1,0,0,0),(0,1,0,0),(1,1,0,0),(1,2,0,0)]
    V += [(*points[z],1,0) for z in A]+[(*points[z],0,1) for z in C]
    n = len(V)
    ids,card = masks(n)
    full = (1<<n)-1
    annihilators = np.zeros(1<<n,dtype=np.int16)
    planes = set()
    for v in normals:
        h = sum(1<<i for i,w in enumerate(V) if sum(a*b for a,b in zip(v,w))%3==0)
        planes.add(h)
        annihilators += ((ids & (full^h))==0)
    lookup = np.full(41,-1,dtype=np.int16)
    lookup[[40,13,4,1,0]] = range(5)
    rn = lookup[annihilators]
    assert rn.min()==0 and rn[-1]==4
    planes = sorted(h for h in planes if rn[h]==3)
    lines = {p&q for p,q in combinations(planes,2) if rn[p&q]==2}
    hist = lambda flats: tuple(sorted(Counter(s.bit_count() for s in flats).items()))
    cyclic = np.ones(1<<n,dtype=bool)
    for i in range(n):
        b = 1<<i
        rr = rn.reshape(-1,2*b)
        cyclic.reshape(-1,2*b)[:,b:] &= (rr[:,b:]==rr[:,:b])
    dualrank = card-4+rn[::-1]
    loc = [np.flatnonzero(cyclic[::-1] & (dualrank==j)) for j in range(n-3)]
    assert loc[0].tolist()==[0] and loc[-1].tolist()==[full]
    independent_sizes = card[card==rn]
    tutte01 = sum((-1)**(4-k)*int(np.count_nonzero(independent_sizes==k)) for k in range(5))
    return loc,(hist(lines),hist(planes)),tutte01

def chow(n,loc):
    r = n-4
    F = [np.zeros((len(a),j+1),dtype=np.int64) for j,a in enumerate(loc)]
    F[0][0,0] = 1
    bound = 0
    for i in range(r):
        assert F[i].min()>=0
        # Absolute bound for all subset sums and subsequent shifted additions.
        bound += (i+1)*len(loc[i])*int(F[i].max())
        if bound >= 2**63 and F[0].dtype != object:
            F = [a.astype(object) for a in F]
        Z = np.zeros((1<<n,i+1),dtype=F[0].dtype)
        Z[loc[i]] = F[i]
        for k in range(n):
            b = 1<<k
            a = Z.reshape(-1,2*b,i+1)
            a[:,b:] += a[:,:b]
        for j in range(i+1,r+1):
            v = Z[loc[j]]
            if (j-i)%2==0:
                v = -v
            for k in range(j-i+1):
                F[j][:,k:k+i+1] += v
    H = [0]*(r+1)
    xH = [0]*(r+1)
    for j in range(r+1):
        for k,v in enumerate(F[j].astype(object).sum(axis=0)):
            v = int(v)*(-1)**(r-j)
            H[k+r-j] += v
            xH[k] += v
    assert H[-1]==0 and xH==[0]+H[:-1] and H[:-1]==H[-2::-1]
    return tuple(H[:-1])

def gamma(H):
    D = len(H)-1
    G = []
    for k in range(D//2+1):
        G.append(H[k]-sum(c*comb(D-2*i,k-i) for i,c in enumerate(G)))
    assert all(c>0 for c in G)
    return tuple(G)

x = sp.Symbol("x")
def variations(signs):
    v = [s for s in signs if s]
    return sum(a!=b for a,b in zip(v,v[1:]))
@lru_cache(None)
def sturm(H):
    P = sp.Poly.from_list(list(reversed(H)),x,domain=sp.QQ)
    Q = P.sqf_part()
    seq = Q.sturm()
    s = [sp.sign(f.LC()) for f in seq]
    return (Q.degree(),variations([a*(-1)**f.degree() for a,f in zip(s,seq)]),
            variations([sp.sign(f.nth(0)) for f in seq]),variations(s))

rows = []
for A,B in combinations_with_replacement(patches,2):
    if len(A)+len(B)>11:
        continue
    stab = [g for g in GL if transcanon(image(A,lin[g]))==transcanon(A)]
    # Independent translations of the two patches extend linearly in dimension
    # four; negation of the second patch extends by negating coordinate four.
    action = {lin[tuple((s*a)%3 for a in h)] for h in stab for s in (1,2)}
    classes = defaultdict(list)
    for g in GL:
        C = image(B,lin[g])
        key = min(transcanon(image(C,p)) for p in action)
        classes[key].append(g)
    for gs in classes.values():
        g = min(gs)
        C = image(B,lin[g])
        loc,hist,tutte01 = geometry(A,C)
        n = len(A)+len(B)+4
        H = chow(n,loc)
        assert H[0]==tutte01
        G = gamma(H)
        cert = sturm(H)
        row = dict(A=A,B=B,g=g,n=n,H=H,G=G,hist=hist,cert=cert,
                   multiplicity=len(gs),flats=sum(map(len,loc)))
        rows.append(row)
        if cert!=(n-5,n-5,0,0):
            print("EXCEPTION",row,flush=True)

def evalscaled(G,t):
    p,q = t.numerator,t.denominator
    return sum(c*p**i*q**(len(G)-1-i) for i,c in enumerate(G))

for n in sorted({z['n'] for z in rows}):
    R = [z for z in rows if z['n']==n]
    Gs = {z['G'] for z in R}
    d = (n-5)//2
    cuts = []
    for k in range(-24,17):
        t = -Fraction(2)**k
        signed = [(-1)**(len(cuts)+1)*evalscaled(G,t) for G in Gs]
        if min(signed)>0:
            cuts.append((str(t),min(signed)))
            if len(cuts)==d-1:
                break
    print("n",n,"pairs",len({(z['A'],z['B']) for z in R}),
          "GL cases",sum(z['multiplicity'] for z in R),"orbit reps",len(R),
          "distinct H",len(Gs),"Sturm tuples",{z['cert'] for z in R},
          "cuts and minimum signed cleared values",cuts,
          "flat range",(min(z['flats'] for z in R),max(z['flats'] for z in R)),flush=True)

pairs = defaultdict(list)
byhist = defaultdict(list)
for z in rows:
    pairs[z['A'],z['B']].append(z)
    byhist[z['n'],z['hist']].append(z)
collisions = [v for v in byhist.values() if len({z['H'] for z in v})>1]
print("histogram pairs globally",len(byhist),"with multiple H",len(collisions))
for v in collisions[:1]:
    print("collision",v[0],next(z for z in v if z['H']!=v[0]['H']))
extremes = []
for R in pairs.values():
    lo,hi = min(R,key=lambda z:sum(z['H'])),max(R,key=lambda z:sum(z['H']))
    extremes.append((Fraction(sum(hi['H']),sum(lo['H'])),lo,hi))
ratio,lo,hi = max(extremes,key=lambda a:a[0])
print("pairs where twisting changes H",sum(q>1 for q,_,_ in extremes),"of",len(pairs))
print("greatest within-pair H(1) ratio",ratio)
print("lower",lo)
print("upper",hi)
```
