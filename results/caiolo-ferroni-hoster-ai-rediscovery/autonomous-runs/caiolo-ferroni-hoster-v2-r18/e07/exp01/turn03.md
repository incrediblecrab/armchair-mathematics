```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product, combinations_with_replacement
from math import comb
from fractions import Fraction
import numpy as np

# Both earlier Hall tests used (m-1)&m with a changing mask. That visits
# only a suffix chain, not every submask. Use an exhaustive subset predicate.
V = (7, 56, 9, 18, 36)
E = list(product(range(3), range(3), range(2), range(2), range(2)))
ei = {e:i for i,e in enumerate(E)}
top = (6,31,0)
Q = np.arange(2,18,dtype=object)
one = np.ones(16,dtype=object)
def bits(s):
    return [i for i in range(s.bit_length()) if s & (1<<i)]
def sub(s):
    return [j for j in range(1,s+1) if j & s == j]
assert all(len(sub(s)) == 2**s.bit_count()-1 for s in range(64))

@cache
def catalog(d,k):
    full = (1<<d)-1
    if k>d-k:
        return [(tuple(m.bit_count()-(d-k)+R[full^m] for m in range(full+1)),w)
                for R,w in catalog(d,d-k)]
    if not k:
        return [((0,)*(full+1),one)]
    ans = []
    for piv in combinations(range(d),k):
        order = piv+tuple(j for j in range(d) if j not in piv)
        perm = [sum(1<<order.index(j) for j in bits(m)) for m in range(full+1)]
        def grow(R,w,a):
            if a==d:
                ans.append((tuple(R[i] for i in perm),w))
                return
            pre = sum(1<<i for i in range(k) if piv[i]<order[a])
            def branch(ext,f):
                if ext[pre]==R[pre] and np.any(f):
                    grow(R+tuple(ext),w*f,a+1)
            branch(R,1)
            pts = []
            for i in range(a):
                b = 1<<i
                if R[b] and all(R[b|p]==2 for p in pts):
                    pts.append(b)
                    branch(tuple(R[m|b] for m in range(1<<a)),Q-1)
            if k==1:
                return
            def novel(lines,count):
                ext = tuple(r if r==k or (r==2 and any(m&~L==0 for L in lines))
                            else r+1 for m,r in enumerate(R))
                branch(ext,(Q-1)*count)
            if k==2:
                novel((),Q+1-len(pts))
                return
            lines = sorted({sum(1<<i for i in range(a) if R[p|b|(1<<i)]==2)
                            for p,b in combinations(pts,2)})
            # Before the sixth column there are at most five occupied points.
            # Three occupied secants through an unoccupied point need six.
            doubles = [(L,J) for L,J in combinations(lines,2)
                       if not any(p&L&J for p in pts)]
            free = Q*Q+Q+1-len(pts)-len(doubles)
            for pair in doubles:
                novel(pair,1)
            for L in lines:
                single = Q+1-sum(bool(p&L) for p in pts)-sum(L in z for z in doubles)
                novel((L,),single)
                free = free-single
            novel((),free)
        grow(tuple(m.bit_count() for m in range(1<<k)),one,k)
    return ans

@cache
def gauss(d,k):
    return one if k in (0,d) else gauss(d-1,k-1)+Q**k*gauss(d-1,k)

# Independent finite-field check of every labeled rank-table multiplicity
# in the only nontrivial catalog ranks (the others follow by duality).
def rref_catalog(q,d,k):
    nmask = 1<<d
    masks = np.arange(nmask)
    dual = [v for v in product(range(q),repeat=k) if next((a for a in v if a),0)==1]
    lut = np.full(len(dual)+1,-50,dtype=np.int8)
    for j in range(k+1):
        lut[(q**j-1)//(q-1)] = j
    result = Counter()
    for piv in combinations(range(d),k):
        free = [(i,j) for i in range(k) for j in range(piv[i]+1,d) if j not in piv]
        for start in range(0,q**len(free),2048):
            ids = np.arange(start,min(start+2048,q**len(free)))
            a = np.zeros((len(ids),k,d),np.int16)
            a[:,np.arange(k),piv] = 1
            for i,j in free:
                a[:,i,j] = ids%q
                ids = ids//q
            count = np.zeros((len(a),nmask),np.int16)
            for v in dual:
                supp = ((np.asarray(v,np.int16)@a%q != 0) @ (1<<np.arange(d)))
                count[np.arange(len(a)),supp] += 1
            for i in range(d):
                hi = masks[masks & (1<<i) != 0]
                count[:,hi] += count[:,hi^(1<<i)]
            nul = lut[count[:,(nmask-1)^masks]]
            assert nul.min()>=0
            ranks = (k-nul).astype(np.uint8)
            result.update(map(bytes,ranks))
    return result

for d in range(7):
    for k in range(d+1):
        cat = catalog(d,k)
        assert np.array_equal(sum(w for _,w in cat),gauss(d,k))
        assert all(np.all(w>=0) for _,w in cat)
        if 0<k<=d-k:
            for q in (2,3):
                counts = Counter()
                for R,w in cat:
                    counts[bytes(R)] += int(w[q-2])
                assert +counts == rref_catalog(q,d,k)
print("All labeled rational rank-table counts agree with actual RREF at q=2,3.",flush=True)

edata = []
for e in E:
    active = sum(1<<i for i in range(5) if e[i])
    tests = [(s,sum(e[i] for i in bits(s))) for s in sub(active)]
    edata.append((e,active,tests))

@cache
def inventory(d,I):
    axes = sorted({j for i in bits(I) for j in bits(V[i])})
    assert len(axes)<=d
    masks = [sum(1<<axes.index(j) for j in {a for i in bits(s&I) for a in bits(V[i])})
             for s in range(32)]
    out = {}
    for h in range(d+1):
        profiles = {}
        for R,w in catalog(d,d-h):
            g = tuple(R[m] for m in masks)
            profiles[g] = profiles.get(g,0)+w
        for g,w in profiles.items():
            inside = sum(1<<i for i in bits(I) if not g[1<<i])
            for e,active,tests in edata:
                if active & ~(I^inside) or any(g[s]<=v for s,v in tests):
                    continue
                key = (h,inside,e)
                out[key] = out.get(key,0)+w
    return tuple((h,J,e,w) for (h,J,e),w in out.items())

@cache
def edges(T):
    d,I,b = T
    out = []
    for h,J,e,w in inventory(d,I):
        for l in range(b+1):
            t = sum(e)+l
            p = d+b-h-t
            assert p>=0
            if p:
                out.append(((h,J,t),p,e,w*comb(b,l)))
    return out

@cache
def shift(J,e):
    src,dst = [],[]
    for i,f in enumerate(E):
        if all(not f[j] or J & (1<<j) for j in range(5)):
            assert all(not (a and b) for a,b in zip(e,f))
            src.append(i)
            dst.append(ei[tuple(a+b for a,b in zip(e,f))])
    return np.array(src),np.array(dst)

@cache
def inversion(T):
    H = np.zeros((len(Q),len(E),7),dtype=object)
    if T[0]+T[2]==0:
        H[:,0,0] = 1
    else:
        for L,p,e,w in edges(T):
            src,dst = shift(L[1],e)
            z = inversion(L)[:,src,:]*(w if p%2 else -w)[:,None,None]
            for j in range(p+int(T!=top)):
                H[:,dst,j:] += z[:,:,:7-j]
    return H

@cache
def flags(T):
    f = np.zeros((len(Q),len(E),32),dtype=object)
    f[:,0,0] = 1
    for L,p,e,w in edges(T):
        j = L[0]+L[2]
        if j:
            src,dst = shift(L[1],e)
            b = 1<<(j-1)
            f[:,dst,b:2*b] += flags(L)[:,src,:b]*w[:,None,None]
    return f

H = inversion(top)
assert not np.any(H[:,:,6]) and np.array_equal(H[:,:,:6],H[:,:,5::-1])
A = H[:,:,0]
B = H[:,:,1]-5*A
C = H[:,:,2]-10*A-3*B
G = np.stack((A,B,C),axis=-1)
beta = flags(top).copy()
for i in range(5):
    for s in range(32):
        if s & (1<<i):
            beta[:,:,s] -= beta[:,:,s^(1<<i)]
g = np.zeros_like(G)
for s in range(16):
    if not s & (s<<1):
        g[:,:,s.bit_count()] += beta[:,:,31^s]
assert np.array_equal(g,G)
assert all(A[i,0]==int(q)**15 for i,q in enumerate(Q))
print("Corrected incidence inversion and independent flag sum agree on",
      G.size,"entries before q interpolation.",flush=True)

def axis(a,M,i):
    z = np.moveaxis(a,i,0)
    M = np.asarray(M,dtype=object)
    return np.moveaxis((M @ z.reshape(z.shape[0],-1)).reshape((len(M),)+z.shape[1:]),0,i)

def diff(a,axes=None):
    for i in (range(a.ndim) if axes is None else axes):
        m = a.shape[i]
        a = axis(a,[[(-1)**(u-v)*comb(u,v) if v<=u else 0 for v in range(m)]
                    for u in range(m)],i)
    return a

def evaluate(a,grids):
    for i,grid in enumerate(grids):
        a = axis(a,[[comb(u,j) for j in range(a.shape[i])] for u in grid],i)
    return a

def summary(name,z):
    print(name,"(+/0/-), origin:",*(int(np.count_nonzero(c)) for c in (z>0,z==0,z<0)),
          z.flat[0])

# A branch in rational dimension d choosing an h-space has q-degree at
# most h(d-h): its polynomial count is bounded by the Gaussian binomial
# at all prime powers. Along a flag the sum is <= binom(6,2).
shape = (16,3,3,2,2,2)
coef = diff(G.reshape(shape+(3,)),[0])
for j in range(3):
    summary("ABC"[j]+" Newton coefficients",coef[...,j])
multgrid = [range(2*m-1) for m in shape[1:]]
vals = evaluate(coef,[range(62)]+multgrid)
a,b,c = np.moveaxis(vals,-1,0)
bb = b*b
D = bb-4*a*c
dc,bc = diff(D[:31]), diff(bb[:31])
summary("D joint Newton coefficients",dc)
summary("4D-B^2 joint Newton coefficients",4*dc-bc)
if np.all(bc>=0) and np.all(dc[bc==0]>=0):
    print("joint certified D/B^2 lower bound:",
          min(Fraction(x,y) for x,y in zip(dc.flat,bc.flat) if y))
for i in range(2):
    dn,bn = diff(D[i]),diff(bb[i])
    summary("D, multiplicities only, q="+str(i+2),dn)
    if np.all(bn>=0) and np.all(dn[bn==0]>=0):
        print("fixed-field certified lower bound:",min(Fraction(x,y) for x,y in zip(dn.flat,bn.flat) if y))

# Is the bare geometry extremal at every q, not just on a finite grid?
d0 = D[:,0:1,0:1,0:1,0:1,0:1]
b0 = bb[:,0:1,0:1,0:1,0:1,0:1]
gap = diff((D*b0-d0*bb)[:61])
summary("D(n) B(0)^2 - D(0) B(n)^2 joint Newton coefficients",gap)
d0,b0 = d0.ravel(),b0.ravel()
mono = diff((d0[:-1]*b0[1:]-d0[1:]*b0[:-1])[:61])
summary("bare normalized margin decreasing, cross-multiplied forward step",mono)
dd,bd = diff(d0[:31]),diff(b0[:31])
i,j = max(np.flatnonzero(dd)),max(np.flatnonzero(bd))
print("bare D and B^2 degrees, leading Newton coefficient ratio:",i,j,Fraction(dd[i],bd[j]))

for q in (2,3):
    for ns in [(0,0,0,0,0),(17,2,1,5,11),(1,4,0,16,256)]:
        abc = tuple(evaluate(coef,[[q-2]]+[[n] for n in ns]).flat)
        a,b,c = abc
        print("q, n, corrected ABC, D:",q,ns,abc,b*b-4*a*c)

grid = [0,1,4,16,64,256]
fields = [2,3,5,8,11,17,31,101]
sample = evaluate(coef,[[q-2 for q in fields]]+[grid]*5)
hit = None
for i,q in enumerate(fields):
    best = None
    count = 0
    for rows in combinations_with_replacement(range(len(grid)),2):
        for cols in combinations_with_replacement(range(len(grid)),3):
            idx = rows+cols
            ns = tuple(grid[t] for t in idx)
            a,b,c = sample[(i,)+idx]
            v = b*b-4*a*c
            if v<0 and hit is None:
                hit = (q,ns,(a,b,c),v)
            val = Fraction(v,b*b)
            if best is None or val<best[0]:
                best = (val,ns)
            count += 1
    print("q, tested, minimum sampled D/B^2, minimizer:",q,count,*best)
print("first counterexample:",hit)
```
