```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from fractions import Fraction as F
from time import monotonic
import warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix
warnings.simplefilter("ignore", OptimizeWarning)
start = monotonic()

def hist(n,k):
    if not k:
        yield (n,)
    else:
        for i in range(n+1):
            for t in hist(n-i,k-1): yield (i,)+t

def sparse(rows,n):
    I=[]; J=[]; X=[]
    for i,(r,b) in enumerate(rows):
        for j,x in r:
            I.append(i); J.append(j); X.append(x)
    A=coo_matrix((np.array(X,dtype=np.int64),(I,J)),shape=(len(rows),n)).tocsr()
    A.sum_duplicates(); A.eliminate_zeros()
    return A,np.array([b for r,b in rows],dtype=np.int64)

# Eliminate all edge variables in the first-moment relaxation. For any
# subset T of neighbors, sum_{y in T}(p_y-p_x) <= k(1-p_x), and the
# opposite sum is <= k*p_x. Enumerate subsets of neighbor orbits.
def small(k,m):
    H=list(hist(m,k)); ix={h:i for i,h in enumerate(H)}
    R=[]; keys=[]
    root=(m,)+(0,)*k; target=(m-1,)+(0,)*(k-1)+(1,)
    for h in H:
        ns=[]
        for w,n in enumerate(h):
            for dw,d in [(1,k-w),(-1,w)]:
                if n*d:
                    g=list(h); g[w]-=1; g[w+dw]+=1
                    ns.append((tuple(g),n*d))
        for r in range(1,len(ns)+1):
            for subset in combinations(ns,r):
                for sign in (-1,1):
                    R.append(([(ix[g],sign*d) for g,d in subset]+
                              [(ix[h],sign*(k-sum(d for g,d in subset)))],
                              k if sign==1 else 0))
                    keys.append((h[1:],sign,[(g[1:],d) for g,d in subset]))
    A,b=sparse(R,len(H))
    c=np.zeros(len(H),dtype=np.int64); c[ix[target]]=-1
    bounds=[(0,0) if h==root else (0,1) for h in H]
    res=linprog(c,A_ub=A,b_ub=b,bounds=bounds,method='highs')
    assert res.success
    y=[F(float(z)).limit_denominator(100000) for z in res.ineqlin.marginals]
    assert all(v<=0 for v in y)
    rc=list(map(F,map(int,c)))
    for u,(row,_) in zip(y,R):
        if u:
            for j,a in row: rc[j]-=u*a
    bound=-sum(u*int(bi) for u,bi in zip(y,b))-sum(min(0,r) for h,r in zip(H,rc) if h!=root)
    print("first moment",k,m,"exact upper",bound,flush=True)
    if m==5:
        print("short certificate (center (#weight1,#weight2), sign, neighbors with multiplicities; multiplier):")
        for t,u in zip(keys,y):
            if u: print(t,str(-u))
        print("nonzero reduced costs",[(h[1:],str(r)) for h,r in zip(H,rc) if r],flush=True)

small(2,4)
small(2,5)

# Full star/square model. Each square has one scalar per label-pattern
# orbit, each star one per (label, marked-row multiset). Only the moments
# of orders 0,1,2 at a corner need to be identified. Optimize the unpinned
# target directly so the dual, rather than a solver status, is checkable.
def model(k,m,radius):
    H={h for h in hist(m,k) if radius is None or sum(i*n for i,n in enumerate(h))<=radius}
    root=(m,)+(0,)*k; target=(m-1,)+(0,)*(k-1)+(1,)
    V={}; R=[]
    def var(key):
        if key not in V: V[key]=len(V)
        return V[key]
    def pair(key): return tuple(var(key+(s,)) for s in (0,1))
    v={h:pair(('v',h)) for h in sorted(H)}
    for vs in v.values(): R.append(([(j,1) for j in vs],1))
    R.append(([(v[root][1],1)],0))
    S=defaultdict(dict); T=defaultdict(dict)
    for h in sorted(H):
        for w in range(k):
            if not h[w]: continue
            g=list(h); g[w]-=1; g[w+1]+=1; g=tuple(g)
            if g not in H: continue
            ep=pair(('e',h,w))
            S[h][w,0]=ep; S[g][w+1,1]=ep[::-1]
            R.append(([(v[g][1],1),(v[h][1],-1),(ep[0],-1),(ep[1],1)],0))
    def angle(a,b,same): return (same,)+tuple(sorted((a,b)))
    def sq(rest,a,b):
        same=b is None
        hs=[]; ds=[]
        for q in range(4):
            i,j=q&1,q>>1
            g=list(rest)
            if same:
                w=a+i+j; g[w]+=1; dirs=((w,i),(w,j))
            else:
                u,w=a+i,b+j; g[u]+=1; g[w]+=1; dirs=((u,i),(w,j))
            g=tuple(g)
            if g not in H: return
            hs.append(g); ds.append(dirs)
        sym=same or a==b
        ps=[]
        for z in range(16):
            if any(h==root and z>>q&1 for q,h in enumerate(hs)): continue
            tr=(z&9)|((z&2)<<1)|((z&4)>>1)
            ps.append((z,var(('q',rest,a,b,min(z,tr) if sym else z))))
        R.append(([(j,1) for z,j in ps],1))
        for q,h in enumerate(hs):
            if sym and q==2: continue
            R.append(([(j,1) for z,j in ps if z>>q&1]+[(v[h][1],-1)],0))
            t=angle(*ds[q],same)
            if t not in T[h]: T[h][t]=pair(('a',h,t))
            for s in (0,1):
                R.append(([(j,1) for z,j in ps if (z>>q&1)==s and
                           (z>>(q^1)&1)!=s and (z>>(q^2)&1)!=s]+[(T[h][t][s],-1)],0))
        for q,e in ((0,0),(0,1),(1,1),(2,0)):
            if sym and (q,e) in ((0,1),(2,0)): continue
            ep=S[hs[q]][ds[q][e]]
            R.append(([(j,1) for z,j in ps if z>>q&1 and not (z>>(q^(1<<e))&1)]+[(ep[1],-1)],0))
    for rest in hist(m-1,k):
        for a in range(k-1): sq(rest,a,None)
    for rest in hist(m-2,k):
        for a,b in combinations_with_replacement(range(k),2): sq(rest,a,b)
    for h in sorted(H):
        def marks(bits):
            yield ()
            for i,t in bits: yield (t,)
            for (i,t),(j,u) in combinations(bits,2):
                z=angle(t,u,i==j)
                if z in T[h]: yield z
        bits=[]
        for i,w in enumerate(w for w,n in enumerate(h) for _ in range(n)):
            bits.extend((i,(w,b)) for b in [0]*(k-w)+[1]*w if (w,b) in S[h])
        den=Counter(marks(bits))
        opts=[(w,z,o) for w,n in enumerate(h) if n
              for z in range((k-w if (w,0) in S[h] else 0)+1)
              for o in range((w if (w,1) in S[h] else 0)+1) if z+o]
        def dec(first,left,chosen,used):
            yield chosen
            for i in range(first,len(opts)):
                w,z,o=opts[i]
                if z+o<=left and used[w]<h[w]:
                    used[w]+=1
                    yield from dec(i,left-z-o,chosen+(opts[i],),used)
                    used[w]-=1
        cols=defaultdict(list)
        for d in dec(0,k,(),Counter()):
            cnt=Counter(marks([(i,(w,b)) for i,(w,z,o) in enumerate(d) for b in [0]*z+[1]*o]))
            for s in range(1 if h==root else 2):
                j=var(('star',h,s,d))
                for t,n in cnt.items(): cols[s,t].append((j,n))
        for t,n in den.items():
            moment=v[h] if not t else S[h][t[0]] if len(t)==1 else T[h][t]
            for s in (0,1): R.append((cols[s,t]+[(moment[s],-n)],0))
    A,b=sparse(R,len(V))
    c=np.zeros(len(V),dtype=np.int64); c[v[target][1]]=-1
    return A,b,c

def run(k,m,r,limit,method='highs-ds'):
    if monotonic()-start>264: return None
    t=monotonic(); A,b,c=model(k,m,r)
    print("case",k,m,r,'shape',A.shape,method,flush=True)
    avail=min(limit,278-(monotonic()-start))
    if avail<1: return None
    sol=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method=method,
                options={'time_limit':avail,'threads':1})
    print("status",sol.status,"seconds",round(monotonic()-t,2),flush=True)
    if not sol.success: return None
    print("objective", -sol.fun,flush=True)
    if -sol.fun<1-1e-8:
        D=10**8
        ys=[round(D*float(z)) for z in sol.eqlin.marginals]
        # All final certificate operations use unbounded integers.
        rc=[D*int(x) for x in c]
        for i,y in enumerate(ys):
            if y:
                for t in range(A.indptr[i],A.indptr[i+1]):
                    rc[A.indices[t]]-=y*int(A.data[t])
        bound=F(-sum(y*int(bi) for y,bi in zip(ys,b))-sum(min(x,0) for x in rc),D)
        print("exact upper",bound,"scale",D,"dual support",sum(bool(v) for v in ys),flush=True)
        return bound<1
    return False

# Find out whether the certified exclusion extends below k^2+1.
for m,r,limit in [(10,10,22),(9,12,24),(9,15,38),(8,15,38),(8,18,40),
                  (7,16,30),(7,None,40),(6,None,24)]:
    result=run(3,m,r,limit)
    if monotonic()-start>263: break
```

