```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
import numpy as np

# Hard corner not covered by the merged-branch injection:
# lambda1=lambda2, nu1=nu2, mu2=mu3. Vary lambda2-lambda3 without
# a width cutoff. delta2>=3 keeps this away from the old delta1=1 screen.
def cost(p):
    return sum(m*(m-1)//2 for m in Counter(p).values())

@lru_cache(None)
def lr2(A,B,C):
    if any(a>c for a,c in zip(A,C)) or sum(A)+sum(B)!=sum(C):
        return 0
    cells=[(i,j) for i in range(len(A)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]
        ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t
            used[t]+=1
            ans+=rec(k+1)
            used[t]-=1
            del grid[i,j]
            if ans>=2: return 2
        return ans
    return rec(0)

def horn_matrix():
    rows=[]; rhs=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        bucket=defaultdict(list)
        for I in S: bucket[sum(P[I])].append(I)
        for I,J in product(S,repeat=2):
            for K in bucket[sum(P[I])+sum(P[J])]:
                if lr2(P[I],P[J],P[K])!=1: continue
                row=[0]*24
                for i in I: row[i]=1
                for j in J: row[8+j]=1
                for k in K: row[16+k]=-1
                rows.append(row)
                rhs.append(1 if r in (1,7) else 2)
    assert len(rows)==8499
    return np.array(rows,dtype=np.int32),np.array(rhs,dtype=np.int32)

H,rhs=horn_matrix()
direction=np.array(([1,1]+[0]*6)+[0]*8+([1,1]+[0]*6),dtype=np.int32)
slope=H@direction
assert min(slope)==0
fixed=H[slope==0]
fixed_rhs=rhs[slope==0]
print("Horn inequalities stationary as the common top pair grows:",len(fixed))

# Row-count LR rule, all seven class counts, with multiplicities (no cap).
# Row shapes are horizontal prefixes in each letter; squared-off zero
# entries above the triangle are retained to simplify the inequalities.
def class_counts(l,u,n):
    init=(0,)*7
    @lru_cache(None)
    def rec(i,prev,used,p):
        if i==8:
            if used!=u: return init
            return tuple(int(k==p) for k in range(7))
        ans=[0]*7
        row=[0]*8
        target=n[i]-l[i]
        m=i+1
        def put(j,left,above):
            if j==m:
                if left: return
                loc=p
                if i>=2 and row[1]:
                    assert row[1]==1 and not loc
                    loc=i-1
                counts=rec(i+1,tuple(row),tuple(a+b for a,b in zip(used,row)),loc)
                for k,z in enumerate(counts): ans[k]+=z
                return
            hi=min(left,u[j]-used[j])
            if j: hi=min(hi,used[j-1]-used[j])
            if i: hi=min(hi,l[i-1]+above-l[i]-(target-left))
            lo=left if j==m-1 else max(0,left-sum(u[t]-used[t] for t in range(j+1,m)))
            for v in range(lo,hi+1):
                row[j]=v
                put(j+1,left-v,above+prev[j])
            row[j]=0
        put(0,target,0)
        return tuple(ans)
    out=rec(0,(0,)*8,(0,)*8,0)
    rec.cache_clear()
    return out

tails=[tuple(sum(g[i:]) for i in range(6)) for g in product((0,1),repeat=5)]
def boundary(L,U,N,d,b):
    v=L[0]+b+U[0]-1
    return ((L[0]+b,)*2+L,(U[0]+d-2,U[0])+U,(v,v)+N)

# b is the common top-pair displacement. For b>=delta2, the row-3
# column constraints on ones and twos are automatic: there are only
# delta2 lower boxes of those two letters combined. Row-3 threes see the
# end of row 2, so that inequality follows from nu3<=nu2. All upper-row
# counts are independent of b, and hence so are all seven coefficients.
batch=[]; raw=Counter(); minima={}; hist=Counter(); hits=[]; best=None
def flush():
    global best
    if not batch: return
    mat=np.array([sum(q[4],()) for q in batch],dtype=np.int32)
    keep=np.all(fixed@mat.T>=fixed_rhs[:,None],axis=0)
    for (L,U,N,d,B),good in zip(batch,keep):
        if not good: continue
        x=np.array(sum(B,()),dtype=np.int32)
        t=slope>0
        need=rhs[t]-H[t]@x
        inc=max(0,int(np.max((need+slope[t]-1)//slope[t])))
        b=B[0][1]-L[0]+inc
        l,u,n=boundary(L,U,N,d,b)
        assert np.all(H@np.array(l+u+n,dtype=np.int32)>=rhs)
        F=class_counts(l,u,n)
        assert F[0]==F[1]==0  # top pairs coincide: even row 3 cannot host the two
        total=sum(F)
        assert total>0
        hist[d,min(total,10)]+=1
        key=(total,l,u,n,F,b)
        if d not in minima or key<minima[d]: minima[d]=key
        if best is None or key<best: best=key
        if total==3: hits.append(key)
    batch.clear()

for L,U,N0 in product(tails,repeat=3):
    for d in (3,4,5,6):
        shift,rem=divmod(d+sum(L)+sum(U)-sum(N0),6)
        if rem or shift<1: continue
        N=tuple(x+shift for x in N0)
        if any(x>y for x,y in zip(L,N)): continue
        # The positive gap after row 2 of nu must have opened. This is
        # exactly the eventual support; the possible equality endpoint
        # is NOT included in the coverage claim.
        b=max(d,N[0]+2-L[0]-U[0],5-L[0],6+N[-1]-L[0]-U[0])
        B=boundary(L,U,N,d,b)
        l,u,n=B
        if u[0]-u[-1]<5: continue
        costs=tuple(map(cost,B))
        if max(costs)>9 or sum(costs)!=13: continue
        de=np.cumsum(np.array(l)+u-n)
        if de[-1] or min(de[1:6])<2 or max(de[:7])<4: continue
        assert l[0]+u[1]-n[1]==1 and sum(n[2:])-sum(l[2:])-sum(u[2:])==d
        raw[d]+=1
        batch.append((L,U,N,d,B))
        if len(batch)==64: flush()
flush()
print("Tail triples before stationary Horn screen:",sorted(raw.items()))
print("Surviving infinite rays by (delta2,min(coefficient,10)):",sorted(hist.items()))
for d,key in sorted(minima.items()):
    print("minimum",d,"(total,lambda,mu,nu,seven counts,b) =",key)
if best:
    total,l,u,n,F,b=best
    for extra in (1,7):
        assert class_counts(*boundary(l[2:],u[2:],n[2:],sum(n[2:])-sum(l[2:])-sum(u[2:]),b+extra))==F
print("Base-three rays:",hits)
```
