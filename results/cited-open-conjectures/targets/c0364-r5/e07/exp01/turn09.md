```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()

def lr(a,b,c,cap=10,witness=False):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if witness else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); count=0; out=[]
    def visit(k):
        nonlocal count
        if k==len(cells):
            count+=1
            if witness: out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if count==cap: return
    visit(0)
    return out if witness else count

def mask(I): return sum(1<<(j-1) for j in I)
horn=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k],2)!=1: continue
                horn.append((mask(i),mask(j),mask(k)))
                if i!=j: horn.append((mask(j),mask(i),mask(k)))
I,J,K=np.array(horn).T
assert len(I)==8499
subset=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int16)
prefix=subset.cumsum(axis=1,dtype=np.int16)[:,:7]
D=prefix[J]-prefix[K]
assert np.min(D)==0
U,ix=np.unique(D,axis=0,return_inverse=True)
ix=ix.ravel()
cut=[tuple((m>>j)&1 for j in range(7)) for m in range(128)]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
weight=[tuple((m>>j).bit_count() for j in range(8)) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in Counter(t).values()) for t in weight]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

# Complete degree-one basis slice: ANY one invariant side is binary with
# at most four cuts. There is NO bound on gaps, or on excess, on either
# other side. Use every eligible side of each regenerated representative.
orient={}
for p in pats:
    for k,a in enumerate(p):
        if a.bit_count()>4: continue
        b,c=p[:k]+p[k+1:]
        orient[a,b,rev[c]]=p
assert len(set(orient.values()))==len(pats)

@lru_cache(None)
def matching(a,neg,pos):
    return [(s,orient[a,neg|s,pos|s]) for s in range(128)
            if (a,neg|s,pos|s) in orient]

def pareto(V,r):
    # All coefficient vectors are nonnegative. At a failed row split
    # according to its FIRST unfixed coordinate that will increase.
    # This partitions the feasible upper set disjointly. A sole available
    # coordinate can jump by the exact deficit rounded up.
    d=V.shape[1]; zero=(0,)*d
    if not len(r):
        yield zero
        return
    rows={}
    for v,z in zip(V.tolist(),r.tolist()):
        key=tuple(v); rows[key]=max(rows.get(key,0),z)
    if (0,)*d in rows: return
    rr=[(v,z,tuple(j for j,k in enumerate(v) if k)) for v,z in rows.items()]
    rr.sort(key=lambda t:(len(t[2]),-t[1],t[0]))
    def walk(x,locked):
        tight=[]
        for v,z,ids in rr:
            slack=sum(v[j]*x[j] for j in ids)-z
            if slack<0:
                choices=[j for j in ids if not (locked>>j&1)]
                for j in choices:
                    step=(-slack+v[j]-1)//v[j] if len(choices)==1 else 1
                    xx=list(x); xx[j]+=step
                    yield from walk(tuple(xx),locked)
                    locked|=1<<j
                return
            tight.append((v,slack))
        if all(not x[j] or any(sl<v[j] for v,sl in tight) for j in range(d)):
            yield x
    yield from walk(zero,0)

seen=set(); hit=Counter(); coeffs=Counter(); excess=Counter()
three=[]; weakest=None; biggest=None; profiles=0
runs=Counter()
for a in sorted(set(k[0] for k in orient)):
    lam=weight[a]; width=lam[0]
    if width<2: continue
    L=subset@np.array(lam,dtype=np.int16)
    for delta in product(range(1,width),repeat=8):
        if sum(delta)!=sum(lam): continue
        # The J=K Horn rows require strict majorization. In particular
        # 1 <= nu_i-mu_i <= lambda_1-1, justifying the full delta range.
        sd=sorted(delta,reverse=True)
        if any(sum(sd[:j])>=sum(lam[:j]) for j in range(1,8)): continue
        diff=[delta[j+1]-delta[j] for j in range(7)]
        neg=sum(1<<j for j,v in enumerate(diff) if v>0)
        pos=sum(1<<j for j,v in enumerate(diff) if v<0)
        choices=matching(a,neg,pos)
        if not choices: continue
        profiles+=1
        ds=subset@np.array(delta,dtype=np.int16)
        # Horn: D_{JK} y >= 1 - lambda_I + delta_K, y=mu gaps.
        req=np.full(len(U),-30000,dtype=np.int16)
        np.maximum.at(req,ix,1-L[I]+ds[K])
        y0=np.maximum(diff,0).astype(np.int16)
        req-=U@y0
        for s,p in choices:
            inds=[j for j in range(7) if s>>j&1]
            ybase=y0+np.array(cut[s],dtype=np.int16)
            V=U[:,inds]
            rhs=req-V.sum(axis=1,dtype=np.int16)
            bad=rhs>0
            for extra in pareto(V[bad],rhs[bad]):
                y=ybase.copy()
                if inds: y[inds]+=extra
                ng=y-diff
                sides=(bytes(cut[a]),bytes(map(int,y)),bytes(map(int,ng[::-1])))
                key=min(b''.join(sorted(sides)),b''.join(sorted(v[::-1] for v in sides)))
                if key in seen: continue
                seen.add(key)
                mu=tuple(int(sum(y[j:])) for j in range(8))
                nu=tuple(v+z for v,z in zip(mu,delta))
                assert np.min(L[I]+(subset@mu)[J]-(subset@nu)[K])>=1
                # With this side binary, a degree-zero residual vanishes
                # there and MUST be a dual pair on the other two sides.
                # Subtracting it leaves delta fixed and decreases y only
                # at common cuts. Check every possible one-unit decrease;
                # monotonicity then rules out every nonzero residual.
                sl=U@(y-y0)-req
                assert min(sl)>=0
                assert all(not e or np.any(sl<U[:,j]) for e,j in zip(extra,inds))
                tr=(mu,lam,nu); n=lr(*tr)
                e=sum(sum(v)-sum(x>0 for x in v) for v in sides)
                cnt=sum(max(v)>1 for v in sides)
                coeffs[n]+=1; hit[p]+=1; excess[e]+=1; runs[cnt]+=1
                if weakest is None or n<weakest[0]: weakest=(n,p,e,tr)
                if biggest is None or e>biggest[0]: biggest=(e,p,n,tr)
                if n<4: three.append((p,tr,n))
print("complete one-binary-side (<=4 cuts) slice, modulo tensor symmetries")
print("straight-weight profiles",profiles,"generator orbits",len(seen),"pattern orbits hit",len(hit))
print("generator counts by number of nonbinary sides",sorted(runs.items()))
print("by total excess",sorted(excess.items()),"by coefficient (10 means >=10)",sorted(coeffs.items()))
print("below four",len(three),three[:12])
print("largest excess",biggest)
print("weakest",weakest,"witnesses",lr(*weakest[3],cap=4,witness=True))
print("elapsed",round(time.monotonic()-start,1))
```
