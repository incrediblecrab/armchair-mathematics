```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Iterate the character/occupancy obstruction down the affine flag.
# Every individual hyperplane fiber is itself a cap with the SAME
# forbidden lengths, even though its total need not be zero. Compute
# necessary bounds on its doubles and singles before allowing its
# histogram upstairs. No assumption on the marked-pair direction count.
start=monotonic()
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def compositions(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]

@lru_cache(None)
def double(p):
    M={(0,0):(1,0,0)}
    for t,b in enumerate(p):
        for _ in range(b):
            N={}
            for (i,j),v in M.items():
                for h,k,z in ((i,j,0),(i+1,j,t),(i,j+1,2*t)):
                    w=N.setdefault((h,k),[0,0,0])
                    for u in range(3): w[(u+z)%3]+=v[u]
            M=N
    return M

@lru_cache(None)
def single(w):
    M=[(1,0,0)]
    for t,b in enumerate(w):
        for _ in range(b):
            M.append((0,0,0))
            for j in range(len(M)-1,0,-1):
                M[j]=tuple(M[j][u]+M[j-1][(u-t)%3] for u in range(3))
    return M

@lru_cache(None)
def allhist(d,s):
    out=[]
    for p in compositions(d):
        if tuple(sorted(p))!=p: continue
        stabilizer=[pi for pi in permutations(range(3))
                    if tuple(p[h] for h in pi)==p]
        for w in compositions(s):
            if all(w<=tuple(w[h] for h in pi) for pi in stabilizer):
                out.append((p,w))
    return tuple(out)

def test(r,d,s,prev,forbid,total=False,core=None):
    n=2*d+s; dirs=(3**r-1)//2
    H=[(p,w) for p,w in allhist(d,s)
       if all(prev[a]>=b for a,b in zip(p,w)) and
       (not total or (2*(p[1]-p[2])+w[1]-w[2])%3==0)]
    if not H: return False,"no fiber types"
    A=[]; rhs=[]
    def add(vals,b):
        vals=list(map(int,vals)); b=int(b); g=abs(b)
        for z in vals: g=gcd(g,abs(z))
        if g:
            A.append([z//g for z in vals]); rhs.append(b//g)
    add([1]*len(H),dirs)
    if core is not None:
        for h in sorted(set(p for p,w in H)|set(core)):
            add([int(p==h) for p,w in H],core.get(h,0))
    for k in (2,3):
        ways=(3**(r+1-k)-1)//2
        for i in range(k+1):
            j=k-i
            if i<=d and j<=s:
                add([sum(C(a,i)*C(b,j) for a,b in zip(p,w)) for p,w in H],
                    C(d,i)*C(s,j)*ways)
    for l in forbid:
        if l>n or (total and n-l in forbid and 2*l>n): continue
        for i in range(d+1):
            for j in range(d-i+1):
                k=l-i-2*j
                if not 0<=k<=s: continue
                size=C(d,i)*C(d-i,j)*C(s,k)
                add([3*sum(v[u]*z[-u%3] for u in range(3))-size
                     for p,w in H for v,z in [(double(p)[i,j],single(w)[k])]],-size)
    a=np.array(A,float); b=np.array(rhs,float)
    scale=np.maximum(1,np.maximum(np.max(abs(a),axis=1),abs(b)))
    a/=scale[:,None]; b/=scale
    res=linprog(np.zeros(len(H)),A_eq=a,b_eq=b,bounds=(0,None),method="highs")
    if res.success: return True,"LP not excluding"
    dual=linprog(b,A_ub=-a.T,b_ub=np.zeros(len(H)),bounds=(-1,1),method="highs")
    if not dual.success: return True,"undecided"
    den=10**14
    w=[round(float(t)*den) for t in dual.x/scale]
    gap=sum(t*z for t,z in zip(w,rhs))-dirs*min(
        sum(t*row[j] for t,row in zip(w,A)) for j in range(len(H)))
    return (False,("Farkas numerator",gap)) if gap<0 else (True,"unverified dual")

# Exact low-dimensional seeds. Normalize an affine basis of the support,
# extend it to every cap containing that basis, then try all assignments
# of weight 1 or 2. At most 2^9 masks occur on any ternary 3-cap.
# The same scalar integer stores a SET of attainable lengths per group
# element; truncation is unnecessary at these small sizes.
def seeds(forbid,dmax):
    best=[-1]*(dmax+1); best[0]=0
    for r in range(4):
        N=3**r
        pts=[tuple((v//3**i)%3 for i in range(r)) for v in range(N)]
        def code(x): return sum(t*3**i for i,t in enumerate(x))
        add=np.array([[code([(a+b)%3 for a,b in zip(g,h)]) for h in pts]
                      for g in pts],int)
        neg=np.array([code([(-a)%3 for a in g]) for g in pts],int)
        frame=(0,)+tuple(3**i for i in range(r))
        forbidden=sum(1<<l for l in forbid)
        @lru_cache(None)
        def record(xs):
            # Cache by canonical support in the fixed ambient coordinates.
            base=np.zeros(N,np.int64); base[0]=1
            for x in xs: base|=base[add[:,neg[x]]]<<1
            if int(base[0])&forbidden: return
            def weigh(j,d,V):
                best[d]=max(best[d],len(xs)-d)
                if d==dmax: return
                for k in range(j,len(xs)):
                    W=V|(V[add[:,neg[xs[k]]]]<<1)
                    if not int(W[0])&forbidden: weigh(k+1,d+1,W)
            weigh(0,0,base)
        def caps(xs,can):
            record(xs)
            for i,z in enumerate(can):
                blocked={int(neg[add[z,x]]) for x in xs}
                caps(xs+(z,),[w for w in can[i+1:] if w not in blocked])
        block=set(frame)|{int(neg[add[x,y]]) for x in frame for y in frame if x!=y}
        caps(frame,[v for v in range(N) if v not in block])
        record.cache_clear()
    return tuple(best)

@lru_cache(None)
def core_marginals(d):
    # All affine relation spaces of the doubled support, up to identical
    # coloring marginals. Enumerate RREF inside the sum-zero hyperplane.
    from itertools import combinations
    words=np.indices((3,)*d,dtype=np.int8).reshape(d,-1).T
    hists=np.array([tuple(sorted(h)) for h in
                    np.stack([(words==t).sum(1) for t in range(3)],axis=1)],np.int16)
    labels,idx=np.unique(hists,axis=0,return_inverse=True)
    mono=next(i for i,h in enumerate(labels) if max(h)==d)
    seen={}
    def save(k,ok,M):
        v=np.bincount(idx[ok],minlength=len(labels))*(3**(8-d+k))
        v[mono]-=3
        assert np.all(v%6==0) and sum(v)//6==1093
        key=tuple(map(int,v//6))
        if key not in seen:
            seen[key]=(k,{tuple(map(int,h)):u for h,u in zip(labels,key) if u},M.tolist())
    save(0,np.ones(len(words),bool),np.empty((0,d),int))
    for k in range(1,d-3):
        uv=np.indices((3,)*k,dtype=np.int8).reshape(k,-1).T
        for piv in combinations(range(d-1),k):
            free=[(i,j) for i in range(k) for j in range(piv[i]+1,d-1) if j not in piv]
            grid=(np.indices((3,)*len(free),dtype=np.int8).reshape(len(free),-1).T
                  if free else [()])
            for lo in range(0,len(grid),128):
                g=grid[lo:lo+128]; M=np.zeros((len(g),k,d),np.int8)
                for i,j in enumerate(piv): M[:,i,j]=1
                for t,(i,j) in enumerate(free): M[:,i,j]=g[:,t]
                M[:,:,-1]=-M[:,:,:-1].sum(2)%3
                for rel in M[np.all(np.count_nonzero(uv[1:]@M%3,axis=2)>=4,axis=1)]:
                    save(k,np.all(words@rel.T%3==0,axis=1),rel)
    return list(seen.values())

for n,D,S,forbid,finals in (
    (27,6,17,(3,6,12,15,21,24),((5,17),(6,15))),
    (30,7,16,(3,15),((7,16),))
):
    prev=seeds(forbid,D)
    print("case",n,"exact rank<=3 maxima of singles for d=0,...:",prev,flush=True)
    for r in (4,5,6):
        bounds=[]; why=Counter()
        for d in range(D+1):
            lo=-1; hi=S+1
            if d and bounds[-1]<S: hi=min(hi,bounds[-1]+1)
            while hi-lo>1:
                s=(hi+lo)//2
                ok,reason=test(r,d,s,prev,forbid)
                why[reason if isinstance(reason,str) else reason[0]]+=1
                if ok: lo=s
                else: hi=s
            bounds.append(lo)
        prev=tuple(bounds)
        print(" rank",r,"upper bounds capped at",S,prev,"decisions",dict(why),
              "seconds",round(monotonic()-start,1),flush=True)
    for d,s in finals:
        status=Counter(); details=[]
        for k,M,rel in core_marginals(d):
            ok,msg=test(7,d,s,prev,forbid,True,M)
            status[k,"open" if ok else "excluded"]+=1
            if ok: details.append((k,rel))
        print(" zero-total full object",n,d,s,"decisions by core relation dimension",
              dict(status),"remaining representative relations",details,
              "seconds",round(monotonic()-start,1),flush=True)
```
