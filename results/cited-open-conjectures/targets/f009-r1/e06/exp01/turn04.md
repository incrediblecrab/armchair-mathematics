```python
import os
for lib in ("OPENBLAS", "OMP", "MKL", "BLIS"):
    os.environ[lib + "_NUM_THREADS"] = "1"

from itertools import product
from functools import cmp_to_key, lru_cache
from collections import Counter
from math import gcd
from random import Random
from time import monotonic
import numpy as np
from scipy.spatial import ConvexHull

Z = (0,0)
signs = tuple(product((1,-1),repeat=2))

def neg(p):
    return (-p[0],-p[1])

def rep(p):
    return max(p,neg(p))

def code(p):
    return (p[0]%2) + 2*(p[1]%2)

def wedge(a,b):
    return a[0]*b[1]-a[1]*b[0]

def turn(a,b,c):
    return wedge((b[0]-a[0],b[1]-a[1]),(c[0]-a[0],c[1]-a[1]))

def angle(a,b):
    d = wedge(a,b)
    return (d<0)-(d>0) if d else (a>b)-(a<b)

@lru_cache(None)
def witness(a,b):
    if not code(a):
        return a
    x,y = b[0]-a[0],b[1]-a[1]
    n = gcd(x,y)
    p = a[0]+x//n,a[1]+y//n
    return None if code(p) else p

def catalog(r,R,maxhalf):
    # A polygon is determined by its angle-ordered half of the antipodal pairs.
    L = sorted((p for p in product(range(-R,R+1),repeat=2)
                if p>Z and code(p)<2**r),key=cmp_to_key(angle))
    found = set()
    def visit(i,S):
        k = len(S)
        if k>=2 and witness(S[-1],neg(S[0])) is not None and (
            turn(S[-2],S[-1],neg(S[0]))>0 and turn(S[-1],neg(S[0]),neg(S[1]))>0):
            found.add(min(tuple(sorted(S)),
                          tuple(sorted(rep((x,-y)) for x,y in S))))
        if k>=maxhalf:
            return
        for j in range(i,len(L)):
            p = L[j]
            if k and (wedge(S[-1],p)<=0 or witness(S[-1],p) is None):
                continue
            if k>=2 and turn(S[-2],S[-1],p)<=0:
                continue
            visit(j+1,S+(p,))
    visit(0,())
    return sorted(found)

@lru_cache(None)
def data(P):
    S = sorted(P,key=cmp_to_key(angle))
    V = S+[neg(p) for p in S]
    H = []
    for i,b in enumerate(V):
        a = V[i-1]
        dx,dy = b[0]-a[0],b[1]-a[1]
        n = dy,-dx
        H.append((*n,n[0]*a[0]+n[1]*a[1]))
    return np.array(H,dtype=np.int64),sum(wedge(V[i-1],v) for i,v in enumerate(V))

@lru_cache(None)
def slicegrid(P,m,r):
    H,_ = data(P)
    X = np.array([p for p in product(*[range(-m*max(abs(v[j]) for v in P),
                                              m*max(abs(v[j]) for v in P)+1) for j in (0,1)])
                  if p>=Z and code(p)<2**r],dtype=np.int64)
    gap = m*H[:,2]-X@H[:,:2].T
    good = (gap>=0).all(axis=1)
    X,gap = X[good],gap[good]
    c = X[:,0]%2+2*(X[:,1]%2)
    w = 1+np.any(X!=0,axis=1).astype(np.int64)
    return X,w,c,int(w[c==0].sum()),int(w[(c==0)&(gap>0).all(axis=1)].sum())

def coupled(A,B,m,r):
    X,w,c,a,ai = slicegrid(A,m,r)
    Y,v,e,b,bi = slicegrid(B,m,r)
    i,j = np.nonzero(c[:,None]==e)
    return np.column_stack((X[i],Y[j])),w[i]*v[j],(a,b,1),(ai,bi,1)

def minimal(A,B,r):
    af,bf = {a for a in A if code(a)},{b for b in B if code(b)}
    pure = {(a,Z) for a in A if not code(a)} | {(Z,b) for b in B if not code(b)}
    X,Y = (list(map(tuple,slicegrid(P,1,r)[0].tolist())) for P in (A,B))
    opt = [[(a,b) for b in Y if code(b)==code(a)] for a in sorted(af)]
    opt += [[(a,b) for a in X if code(a)==code(b)] for b in sorted(bf)]
    for row in opt:
        row.sort(key=lambda t:(not (t[0] in af and t[1] in bf),sum(x*x for p in t for x in p),t))
    seen = set()
    def visit(i,S):
        if i==len(opt):
            key = tuple(sorted(pure|{(a,b) for a,b in S if not any(
                (a==c and b<d and not wedge(b,d)) or
                (b==d and a<c and not wedge(a,c)) for c,d in S)}))
            if key not in seen:
                seen.add(key)
                yield key
            return
        for a,b in opt[i]:
            if not any((a==c and a in af and wedge(b,d)) or
                       (b==d and b in bf and wedge(a,c)) for c,d in S):
                yield from visit(i+1,S|{(a,b)})
    yield from visit(0,set())

def count(K,grids):
    V = np.array(sorted({(s*a[0],s*a[1],t*b[0],t*b[1]) for a,b in K for s,t in signs}),
                 dtype=np.int64)
    U = V[ConvexHull(V).simplices]
    D = np.rint(abs(np.linalg.det(U))).astype(np.int64)
    U,D = U[D>0],D[D>0]
    T = np.rint(np.linalg.inv(U)*D[:,None,None]).astype(np.int64)
    assert np.all(U@T == D[:,None,None]*np.eye(4,dtype=np.int64))
    N = T.sum(axis=2)
    keep = (V@N.T<=D).all(axis=0)
    H = np.column_stack((N[keep],D[keep]))
    H = np.unique(H//np.gcd.reduce(abs(H),axis=1)[:,None],axis=0)
    C,E = [],[]
    for m,(X,w,fx,ix) in enumerate(grids,1):
        gap = m*H[:,4]-X@H[:,:4].T
        outer,inner = (gap>=0).all(axis=1),(gap>0).all(axis=1)
        R,strict = X[outer],inner[outer]
        for adj,den in zip(T,D):
            Y = R@adj
            yes = (Y>=0).all(axis=1)&(Y.sum(axis=1)<=m*den-strict.astype(np.int64))
            R,strict = R[~yes],strict[~yes]
            if not len(R):
                break
        assert not len(R), ("uncertified",K,m,R[:1])
        C.append((int(w[outer].sum()),)+fx)
        E.append((int(w[inner].sum()),)+ix)
    return np.array(C),np.array(E)

def run(r,R,maxhalf):
    polys = catalog(r,R,maxhalf)
    frac = sorted((P for P in polys if any(map(code,P))),key=lambda P:(data(P)[1],len(P),P))
    ints = sorted((P for P in polys if not any(map(code,P))),key=lambda P:(data(P)[1],len(P),P))
    print("catalog rank/radius/maxhalf/integral/fractional",r,R,maxhalf,len(ints),len(frac),flush=True)
    rng = Random(74000+100*r+R)
    seen,hist,best = set(),Counter(),{}
    hulls = [0,0]
    visits = [0,0]
    start = monotonic()
    for trial in range(50000):
        mixed = trial%3==0
        if hulls[mixed]>= (240 if mixed else 480):
            if hulls[1]>=240 and hulls[0]>=480:
                break
            continue
        def pick(L):
            limit = (len(L), min(len(L),48), min(len(L),160))[rng.randrange(3)]
            return L[rng.randrange(limit)]
        A,B = tuple(sorted((pick(frac),pick(ints if mixed else frac))))
        if (A,B) in seen or max(max(abs(x) for p in P for x in p) for P in (A,B))!=R:
            continue
        seen.add((A,B))
        grids = None
        for j,K in enumerate(minimal(A,B,r)):
            if j==4:
                break
            if grids is None:
                visits[mixed]+=1
                grids = [coupled(A,B,m,r) for m in (1,2)]
            C,E = count(K,grids)
            t2 = C[1]+np.array([-5,-1,-1,3])*C[0]+np.array([10,-2,-2,2])
            t2[3] = 6
            t3 = E[1]+np.array([-5,-1,-1,3])*E[0]
            for k,(d,x,y,z) in enumerate((t2,t3),2):
                nums = [int(d+s*x+t*y+s*t*z) for s,t in signs]
                assert all(n%4==0 for n in nums)
                mult = tuple(n//4 for n in nums)
                h = min(mult)
                hist[mixed,k,h]+=1
                score = (h,-abs(int(x-y)),len(K))
                if (mixed,k) not in best or score<best[mixed,k][0]:
                    best[mixed,k] = (score,A,B,K,C.tolist(),E.tolist(),(int(d),int(x),int(y),int(z)),mult)
                if h<0:
                    print("DEFICIT",r,R,k,best[mixed,k],flush=True)
                    for P in (A,B):
                        S = sorted(P,key=cmp_to_key(angle))
                        V = S+[neg(p) for p in S]
                        print("slice edge witnesses",[witness(V[i-1],v) for i,v in enumerate(V)],flush=True)
                    return
            hulls[mixed]+=1
            if hulls[mixed]>=(240 if mixed else 480):
                break
        if monotonic()-start>48:
            break
    print("both-frac/one-frac: feasible pairs",visits,"hulls",hulls,flush=True)
    for m,k in sorted(best):
        vals = [h for (i,j,h) in hist if (i,j)==(m,k)]
        print("one-frac?",int(m),"degree",k,"min/zero-hulls/max",min(vals),hist[m,k,0],max(vals),
              "tight",best[m,k],flush=True)
    slicegrid.cache_clear()
    data.cache_clear()

for R,maxhalf in ((3,24),(4,3)):
    for r in (1,2):
        run(r,R,maxhalf)
```
