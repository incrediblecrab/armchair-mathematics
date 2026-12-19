```python
from itertools import combinations, product
from functools import lru_cache
from math import comb
import numpy as np

I = np.int64
def word(*ix):
    return tuple(int(i in ix) for i in range(5))
words = [word(), word(*range(5))] + [word(i) for i in range(5)]
words += [word(i,(i+j)%5) for j in (1,2) for i in range(5)]
X = np.array([w+(1,) for w in words], dtype=I)
Y = np.array([(0,0,0),(0,0,1)]+[(0,0,0)]*5+[(1,0,0)]*5+[(1,1,0)]*5,dtype=I)
xp = X.tolist()
cc = tuple(range(6))

@lru_cache(None)
def minor(b,c):
    if not b: return 1
    return sum((-1)**(len(b)-1+j)*xp[b[-1]][v]*minor(b[:-1],c[:j]+c[j+1:])
               for j,v in enumerate(c) if xp[b[-1]][v])
@lru_cache(None)
def cof(b):
    return tuple((-1)**j*minor(b,cc[:j]+cc[j+1:]) for j in cc)

# Upper parameter order (p,d=q-p,K).  Each cone is simplicial.
cones = [((0,0,1),(0,1,3),(1,1,6)),
         ((0,0,1),(1,0,4),(1,1,6)),
         ((0,1,3),(1,1,6),(2,3,14))]
active = [[] for _ in cones]
for b in combinations(range(17),6):
    det = minor(b,cc)
    if not det: continue
    adj = np.array([[(1 if det>0 else -1)*(-1)**i*v for v in cof(b[:i]+b[i+1:])]
                    for i in range(6)], dtype=I)
    det = abs(det)
    C = adj.T @ Y[list(b)]
    slack = X@C - det*Y
    for j,r in enumerate(cones):
        if np.all(slack@np.array(r).T>=0):
            active[j].append((det,adj,C))
minor.cache_clear()
cof.cache_clear()

# E through m=6; S through m=9; R through m=14.
# Projected words form conv(the independent sets of U_{2,5}, the all-ones word).
# The amount allocated to the all-ones word can be chosen as min(w).
perms = [tuple((a+s*i)%5 for i in range(5)) for s in (1,-1) for a in range(5)]
def act(w,g): return tuple(w[i] for i in g)
xx, wt, ms = [], [], []
for m in range(15):
    seen = set()
    if m<=6: src = product(range(m+1),repeat=5)
    elif m<=9: src = ((a,b,c,c,b) for a,b,c in product(range(m+1),repeat=3))
    else: src = ((a,)*5 for a in range(m+1))
    for w in src:
        if sum(w)-3*min(w)>2*m or w in seen: continue
        rot = int(min(w)==max(w))
        if m<=6:
            o = {act(w,g) for g in perms}
            seen.update(o)
            weights = (len(o),rot,sum(act(v,perms[5])==v for v in o))
        else:
            weights = (0,rot,int(m<=9))
        xx.append(w+(m,)); wt.append(weights); ms.append(m)
xx,wt,ms = (np.array(a,dtype=I) for a in (xx,wt,ms))
def sums(values):
    values = np.asarray(values)
    return np.array([wt[ms==m].T @ values[ms==m] for m in range(15)])
base = sums(np.ones(len(xx),dtype=I))
shear = sums(xx[:,:5].sum(axis=1)-ms)
pars3 = np.array(list(product(range(2),repeat=3)),dtype=I)
mom, rem = [], []
for j,items in enumerate(active):
    A = np.zeros((len(xx),3),dtype=I)
    covered = np.zeros(len(xx),dtype=bool)
    for det,adj,C in items:
        inside = (xx@adj.T>=0).all(axis=1)
        vals = 2*xx[inside]@C
        assert np.all(vals%det==0)
        vals //= det
        assert np.array_equal(A[inside][covered[inside]],vals[covered[inside]])
        A[inside] = vals
        covered |= inside
    assert covered.all()
    mom.append(sums(A))
    rem.append(sums((A@pars3.T)%2))
    print("chamber",j,"uniform supporting simplex bases",len(items),"grid points certified",len(A))
def roof(j,v):
    v = np.array(v,dtype=I)
    return (mom[j]@v-rem[j][:,:,int((v%2)@np.array([4,2,1]))])//2

def cyc(a,n):
    t = np.zeros(a*n+1,dtype=I)
    t[::a] = [(-1)**i*comb(n,i) for i in range(n+1)]
    return t
D = (cyc(1,7),np.convolve(cyc(1,2),cyc(5,1)),np.convolve(cyc(1,3),cyc(2,2)))
B = (cyc(1,7),cyc(5,3),cyc(2,5))
def phi(j,l,x):
    p,d,u,k = x
    h = p+d+u
    N = base + roof(j,(p,d,k)) + roof(l,(u,d,4*h)) - h*shear
    tr = []
    for c in range(3):
        n = len(B[c])-1
        e = np.convolve(B[c],N[:n,c])[:n]
        a = np.convolve(D[c],N[:7,c])[:7]
        assert np.array_equal(np.trim_zeros(np.convolve(e,D[c]),'b'),
                              np.trim_zeros(np.convolve(a,B[c]),'b')), (j,l,x,c)
        tr.append(a)
    E,R,S = tr
    raw = np.array([E+4*R+5*S,E+4*R-5*S,2*(E-R)]).T
    assert (raw%10==0).all()
    return raw//10

def belongs(j,p,d,k):
    if j==0: return (p<=d)&(k>=3*p+3*d)
    if j==1: return (p>=d)&(k>=4*p+2*d)
    return (p<=d)&(k<=3*p+3*d)&(2*k>=5*p+6*d)&(k>=4*p+2*d)

# For fixed parity all multiplicities are affine in x=(p,d,u=H-q,K).
# Rays for u<=d lift each upper ray to both interval endpoints;
# for u>=d add the independent positive u-axis to the u=d lifts.
# Subtract even multiples of rays. Keep one positive d contribution
# when its coefficient is an even integer, so the residual still has d>0.
# Thus each residual coordinate is <= twice the sum of the ray coordinates.
unit = np.eye(4,dtype=I)
par = np.array(list(product(range(2),repeat=4)),dtype=I)
glob = np.full((7,3),10**9,dtype=I)
examples = {}
for j,r in enumerate(cones):
    for l in (0,1):
        rays = {(p,d,d,k) for p,d,k in r}
        if l==0: rays.update((p,d,0,k) for p,d,k in r)
        else: rays.add((0,0,1,0))
        rays = np.array(sorted(rays),dtype=I)
        off = np.array([phi(j,l,v) for v in par])
        slope = np.array([phi(j,l,2*v)-off[0] for v in unit])
        for a,v in enumerate(par):
            for i,e in enumerate(unit):
                assert np.array_equal(phi(j,l,v+2*e)-off[a],slope[i])
        increments = np.einsum("ri,imn->rmn",rays,slope)
        print("region",j,l,"rays",rays.tolist(),"minimum even-ray increment",int(increments.min()))
        if np.any(increments<0):
            print("NEGATIVE SLOPE",[(rays[i].tolist(),np.argwhere(increments[i]<0).tolist()) for i in range(len(rays)) if np.any(increments[i]<0)])
        bound = 2*rays.sum(axis=0)
        low = np.full((7,3),10**9,dtype=I)
        tested = 0
        # Run one p-slice at a time to keep memory bounded.
        duK = np.indices(tuple(bound[1:]+1),dtype=I).reshape(3,-1).T
        for p in range(bound[0]+1):
            d,u,k = duK.T
            ok = (d>0)&belongs(j,p,d,k)&((u<=d) if l==0 else (u>=d))
            x = np.column_stack((np.full(ok.sum(),p,dtype=I),duK[ok]))
            if not len(x): continue
            idx = (x%2)@np.array([8,4,2,1],dtype=I)
            mult = off[idx]+np.einsum("ni,iaj->naj",x//2,slope)
            tested += len(x)
            cur = mult.min(axis=0)
            for i,c in zip(*np.where(cur<glob)):
                v = x[mult[:,i,c].argmin()]
                pp,dd,uu,kk = map(int,v)
                examples[int(i),int(c)] = (pp+dd+uu,kk,pp,pp+dd)
            glob = np.minimum(glob,cur)
            low = np.minimum(low,cur)
        print("region",j,l,"residual box bound",bound.tolist(),"tested",tested,
              "minima degrees 2:5",low[2:6].tolist())
        print("degree-3 sign: twice-parameter slopes",slope[:,3,1].tolist(),
              "parity offsets lexicographic",off[:,3,1].tolist())
print("Global minima [trivial, sign, each 2D], degrees 0:6:",glob.tolist())
print("Attaining parameters (H,K,p,q), degrees 2:5:",
      [[examples[i,c] for c in range(3)] for i in range(2,6)])
```
