```python
import itertools as it, math, time
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Certify integral tile costs for the enriched menu over boxes of affine
# metrics, rather than only sampling metrics. Keep every oriented copy of
# each grid; a tile is charged its own area. Use integer interior sample
# points and integer-checked duals. Unseen arrangement cells are not needed
# for a lower bound. No metric symmetry is assumed inside a box.
S=list(it.permutations(range(4))); E=list(it.combinations(range(4),2))
def canon(v): return min(tuple(sorted(v)),tuple(sorted(-x for x in v)))
types=sorted({canon(v) for v in it.product(range(-4,5),repeat=4)
              if sum(v)==0 and 1<=sum(max(x,0) for x in v)<=4 and math.gcd(*v)==1},
             key=lambda v:(sum(max(x,0) for x in v),v))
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
    else:
        C=[np.array((*a,0)) for a in it.product(range(-4,5),repeat=3)
           if math.gcd(*a)==1 and sum(x*y for x,y in zip(a,v))==0]
        _,A,B=min(((tuple(sorted([int(np.ptp(x)) for x in (a,b,a+b)],reverse=True)),a,b)
          for a,b in it.combinations(C,2) if tuple(np.cross(a[:3],b[:3])) in
          (v[:3],tuple(-x for x in v[:3]))),key=lambda q:q[0])
    A=np.array(A); B=np.array(B)
    cr=np.cross(A[:3]-A[3],B[:3]-B[3])
    h=math.gcd(*cr)
    assert tuple(cr//h) in (v[:3],tuple(-x for x in v[:3]))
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

@lru_cache(None)
def tile(n,t,i,j,k):
    v,A,B,mode,h=spec[t]
    if mode=="edge": return F(1 if k//2 in (0,3) else 3,16)
    if mode=="mid": return F(1,4)
    poly=hull([(F(int(a)*n),F(int(b)*n)) for a,b in zip(A,B)])
    cuts=[(1,0,i+1),(-1,0,-i),(0,1,j+1),(0,-1,-j)]
    if mode=="tri": cuts.append((-1,-1,-i-j-1) if k else (1,1,i+j+1))
    for a,b,c in cuts:
        q=[]
        for x,y in zip(poly,poly[1:]+poly[:1]):
            u=c-a*x[0]-b*x[1]; z=c-a*y[0]-b*y[1]
            if u>=0:q.append(x)
            if u*z<0:q.append(tuple((u*y[l]-z*x[l])/(u-z) for l in (0,1)))
        poly=q
    return abs(sum(x*b-y*a for (x,y),(a,b) in zip(poly,poly[1:]+poly[:1])))/2

def data(n,N):
    d=10000019; rng=np.random.default_rng(1907)
    a=np.sort(rng.integers(1,d,size=(N,3)),axis=1)
    X=n*np.diff(np.column_stack([np.zeros(N,dtype=int),a,np.full(N,d)]),axis=1)
    good=np.min(X,axis=1)>0; groups=[]
    for t,(v,A,B,mode,h) in enumerate(spec):
        codes=[]
        for g in S:
            u=X[:,g]@A; z=X[:,g]@B
            i,f=np.divmod(u,d); j,b=np.divmod(z,d)
            good &= (f!=0)&(b!=0)
            if mode=="edge":
                good &= (f!=b)&(2*(f+b)%d!=0)
                k=2*(2*(f+b)//d)+(f>b)
            elif mode=="mid":
                good &= (f!=b)&(f+b!=d)
                k=2*(f>b)+(f+b>d)
            elif mode=="rect": k=0
            else:
                good &= f+b!=d
                k=(f+b>d).astype(int)
            codes.append(((i+8*n)*(16*n+1)+j+8*n)*8+k)
        groups.append(np.array(codes,dtype="int32"))
    return [g[:,good] for g in groups]

M=4096; Y=2**20; NQ=16
def solvebox(n,raw,lo,hi,limit):
    def perm(edges,g):
        return tuple(edges[E.index(tuple(sorted((g[i],g[j]))))] for i,j in E)
    G=[g for g in S if perm(lo,g)==lo and perm(hi,g)==hi]
    cols=[]; costs=[]
    for t,(v,A,B,mode,h) in enumerate(spec):
        seen=set()
        for p in S:
            if p in seen:continue
            orbit=[tuple(g[i] for i in p) for g in G]
            seen.update(orbit)
            codes=raw[t][[S.index(q) for q in orbit]]
            keys,idx=np.unique(codes,return_inverse=True)
            z=[0]*4
            for i,j in enumerate(p):z[j]=v[i]
            co=[-z[i]*z[j] for i,j in E]
            # Upper bound NQ*‖Lv‖² by the box and by the diameter.
            U=min(sum(c*(b if c>0 else a) for c,a,b in zip(co,lo,hi)),
                  NQ*sum(max(0,x) for x in v)**2)
            if U<=0:return True,0,0
            c=[]
            for key in keys:
                i,j=divmod(int(key)//8,16*n+1)
                f=4*M*tile(n,t,i-8*n,j-8*n,int(key)%8)/h
                assert f>0
                val=math.isqrt(NQ*f.numerator**2//(U*f.denominator**2))
                c.append(val*len(G))
            cols.append(len(costs)+idx.reshape(codes.shape)); costs.extend(c)
    inc=np.concatenate(cols).T.astype("int32")
    cost=np.array(costs,dtype=np.int64)
    rng=np.random.default_rng(319)
    rows=rng.choice(len(inc),min(450,len(inc)),replace=False)
    for itn in range(10):
        a=inc[rows]; nr,nc=a.shape
        C=sparse.coo_matrix((np.ones(a.size,dtype=np.int64),
             (np.repeat(np.arange(nr),nc),a.ravel())),shape=(nr,len(cost))).tocsr()
        r=linprog(cost,A_ub=-C,b_ub=-np.ones(nr),bounds=(0,None),method="highs",
                  options={"time_limit":max(.15,min(6.,limit-time.monotonic()))})
        if not r.success:return False,len(rows),-1
        y=np.floor(np.maximum(-r.ineqlin.marginals,0)*(1-1e-8)*Y).astype(np.int64)
        if int(y.sum())>(M*n*n-1)*Y and np.all(C.T@y<=cost*Y):
            # Surrogate prices are integers on INDIVIDUAL tiles before
            # averaging. Their sum for any integral cover is >= M*n².
            return True,len(rows),r.fun/(M*n*n)
        if time.monotonic()>limit:break
        load=np.concatenate([r.x[inc[j:j+500]].sum(axis=1) for j in range(0,len(inc),500)])
        bad=np.flatnonzero(load<1-1e-7)
        if not len(bad):break
        rows=np.union1d(rows,rng.choice(bad,min(600,len(bad)),replace=False))
    return False,len(rows),r.fun/(M*n*n)

def search(n,N,budget):
    start=time.monotonic(); raw=data(n,N); cache={}; deadline=start+budget
    def normal(lo,hi):
        return min(tuple((lo[j],hi[j]) for j in
                   [E.index(tuple(sorted((g[i],g[k])))) for i,k in E]) for g in S)
    for tree in [[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3)]]:
        todo=[(tuple(NQ if e in tree else 0 for e in E),(NQ,)*6)]
        leaves=0; reject=[]; seen=set()
        while todo and time.monotonic()<deadline:
            lo,hi=todo.pop(0)
            key=normal(lo,hi)
            if key in seen:continue
            seen.add(key)
            if key not in cache:
                cache[key]=solvebox(n,raw,lo,hi,deadline)
            ok,nrows,bd=cache[key]
            if ok:leaves+=1;continue
            j=max(range(6),key=lambda i:hi[i]-lo[i])
            if hi[j]-lo[j]<=1:
                reject.append(key);continue
            mid=(hi[j]+lo[j])//2
            def put(q):return q[:j]+(mid,)+q[j+1:]
            todo.extend([(lo,put(hi)),(put(lo),hi)])
        print("mesh",n,"axis families",len(spec),"tree",tree,"exact box orbits",leaves,
              "pending",len(todo),"unresolved finest",len(reject),"solves",len(cache),
              "seconds",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()>=deadline:break
for n,N,budget in [(4,8000,75),(6,14000,95)]:
    search(n,N,budget)
```
