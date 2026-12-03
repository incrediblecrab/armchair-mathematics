```python
import itertools as it, math, time
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Turn 8 underpriced the midpoint tiles: its weight 6 should be 6*sqrt(2).
# Compute every price here from the determinant of two quotient covectors.
# Include ALL primitive barycentric axes with positive-coordinate sum <= 4.
S4=list(it.permutations(range(4)))
G8=[g for g in S4 if set(g[:2]) in ({0,1},{2,3})]
def canon(v):
    return min(tuple(sorted(v)),tuple(sorted(-x for x in v)))
types=sorted({canon(v) for v in it.product(range(-4,5),repeat=4)
              if sum(v)==0 and 1<=sum(max(x,0) for x in v)<=4 and math.gcd(*v)==1},
             key=lambda v:(sum(max(x,0) for x in v),v))
def basis(v):
    C=[]
    for a in it.product(range(-4,5),repeat=3):
        if not any(a) or sum(x*y for x,y in zip(a,v)) or math.gcd(*a)!=1: continue
        C.append(np.array((*a,0)))
    best=None
    for A,B in it.combinations(C,2):
        cr=np.cross(A[:3],B[:3])
        if not (np.array_equal(cr,v[:3]) or np.array_equal(-cr,v[:3])): continue
        score=tuple(sorted([int(np.ptp(x)) for x in (A,B,A+B)],reverse=True))
        if best is None or score<best[0]: best=score,A,B
    assert best is not None,v
    return best[1],best[2]

spec=[]
for v in types:
    mode="tri"
    if v==canon((1,-1,0,0)):
        v=(1,-1,0,0); A=(0,0,1,0); B=(0,0,0,1); mode="edge"
    elif v==canon((1,1,-1,-1)):
        v=(1,1,-1,-1); A=(1,-1,0,0); B=(0,0,1,-1); mode="mid"
    elif v==canon((-2,1,1,0)):
        v=(-2,1,1,0); A=(0,0,0,1); B=(0,1,-1,0); mode="rect"
    elif v==canon((-3,1,1,1)):
        v=(-3,1,1,1); A=(0,1,-1,0); B=(0,0,1,-1)
    else: A,B=basis(v)
    A=np.array(A); B=np.array(B)
    cr=np.cross(A[:3]-A[3],B[:3]-B[3])
    j=next(i for i in range(3) if v[i])
    h=abs(cr[j]//v[j])
    assert np.array_equal(cr,h*np.array(v[:3])) or np.array_equal(cr,-h*np.array(v[:3]))
    spec.append((v,A,B,mode,h))

def hull(pts):
    pts=sorted(set(pts))
    def half(seq):
        r=[]
        for x,y in seq:
            while len(r)>=2:
                (a,b),(c,d)=r[-2:]
                if (c-a)*(y-b)>(d-b)*(x-a): break
                r.pop()
            r.append((x,y))
        return r
    return half(pts)[:-1]+half(pts[::-1])[:-1]
def area(poly):
    return abs(sum(x*b-y*a for (x,y),(a,b) in zip(poly,poly[1:]+poly[:1])))/2
@lru_cache(None)
def shadow(n,t):
    v,A,B,mode,h=spec[t]
    p=hull([(int(n*a),int(n*b)) for a,b in zip(A,B)])
    assert 2*area(p)==h*n*n*sum(max(x,0) for x in v)
    return p
@lru_cache(None)
def tilearea(n,t,i,j,k):
    mode=spec[t][3]
    if mode=="edge": return (1 if k//2 in (0,3) else 3)/16
    if mode=="mid": return .25
    p=shadow(n,t)
    cuts=[(1,0,i+1),(-1,0,-i),(0,1,j+1),(0,-1,-j)]
    if mode=="tri": cuts.append((-1,-1,-i-j-1) if k else (1,1,i+j+1))
    for a,b,c in cuts:
        q=[]
        for x,y in zip(p,p[1:]+p[:1]):
            u=c-a*x[0]-b*x[1]; z=c-a*y[0]-b*y[1]
            if u>=0: q.append(x)
            if u*z<0: q.append(tuple((u*y[l]-z*x[l])/(u-z) for l in (0,1)))
        p=q
    return area(p)

def model(n,N,G):
    rng=np.random.default_rng(349)
    X=n*rng.dirichlet(np.ones(4),size=N)
    if G is S4: X.sort(axis=1)
    else:
        X[:,:2].sort(axis=1); X[:,2:].sort(axis=1)
        swap=X[:,1]<X[:,3]
        X[swap]=X[swap][:,[2,3,0,1]]
    cols=[]; weights=[]; vectors=[]; groups=[]; typ=[]
    for t,(v,A,B,mode,h) in enumerate(spec):
        seen=set()
        for perm in S4:
            if perm in seen: continue
            orbit=[tuple(g[i] for i in perm) for g in G]
            seen.update(orbit)
            codes=[]
            for g in orbit:
                u=sum(X[:,i]*a for i,a in zip(g,A) if a)
                z=sum(X[:,i]*b for i,b in zip(g,B) if b)
                i=np.floor(u).astype(int); j=np.floor(z).astype(int); f=u-i; l=z-j
                if mode=="edge": k=2*np.floor(2*(f+l)).astype(int)+(f>l)
                elif mode=="mid": k=2*(f>l)+(f+l>1)
                elif mode=="rect": k=0
                else: k=(f+l>1).astype(int)
                codes.append(((i+8*n)*(16*n+1)+j+8*n)*8+k)
            raw=np.stack(codes,axis=1)
            keys,idx=np.unique(raw,return_inverse=True)
            a=np.array([tilearea(n,t,int(k//8//(16*n+1)-8*n),
                                  int(k//8%(16*n+1)-8*n),int(k%8)) for k in keys])
            assert min(a)>0 and sum(a)<=area(shadow(n,t))+1e-6
            # 4*det-normalized area; divide by actual transformed length at solve time.
            cols.append((len(weights)+idx.reshape(raw.shape)).astype('int32'))
            weights.extend(4*len(G)*a/h)
            vec=np.zeros(4,dtype=int); vec[list(perm)]=v
            groups.extend([len(vectors)]*len(a)); vectors.append(vec); typ.extend([t]*len(a))
    return np.concatenate(cols,axis=1),np.array(weights),np.array(vectors),np.array(groups),np.array(typ)

def solve(g,n,s):
    inc,w,v,group,typ=g
    # Squared lengths of 01 and 23 are s; all four crossing edges have length 1.
    lens=np.sqrt((v[:,0]+v[:,1])**2-s*(v[:,0]*v[:,1]+v[:,2]*v[:,3]))
    cost=w/lens[group]; rng=np.random.default_rng(42)
    rows=rng.choice(len(inc),min(450,len(inc)),replace=False)
    for step in range(14):
        a=inc[rows]; nr,nc=a.shape
        M=sparse.coo_matrix((-np.ones(a.size),(np.repeat(np.arange(nr),nc),a.ravel())),
                            shape=(nr,len(cost))).tocsr()
        r=linprog(cost,A_ub=M,b_ub=-np.ones(nr),bounds=(0,None),method="highs",
                  options={"time_limit":16})
        if not r.success: return r.message
        viol=np.maximum(0,1-np.concatenate([r.x[inc[j:j+1000]].sum(axis=1)
                                            for j in range(0,len(inc),1000)]))
        bad=np.flatnonzero(viol>1e-7)
        if not len(bad) or r.fun>n*n*(1-1e-9): break
        sel=rng.choice(bad,min(600,len(bad)),replace=False,p=viol[bad]/sum(viol[bad]))
        rows=np.union1d(rows,sel)
    contrib=np.bincount(typ,weights=r.x*cost)/n**2
    return round(r.fun/n**2,10),len(rows),len(bad),[(spec[i][0],round(x,6)) for i,x in enumerate(contrib) if x>1e-6]

st=time.monotonic()
print("primitive axis types",[s[0] for s in spec],flush=True)
for n,N,G,metrics in [(6,16000,S4,[1]),(10,26000,S4,[1]),(16,40000,S4,[1]),
                      (6,24000,G8,[.1,.5,.85]),(10,38000,G8,[.1,.5,.85])]:
    g=model(n,N,G)
    for s in metrics:
        print("mesh",n,"group",len(G),"s",s,"sample LP",solve(g,n,s),
              "sec",round(time.monotonic()-st,1),flush=True)
        if time.monotonic()-st>220: break
    if time.monotonic()-st>220: break
```
