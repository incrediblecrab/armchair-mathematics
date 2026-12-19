```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
import time
import numpy as np

start=time.monotonic()

def lr(a,b,c,cap=10,witness=False):
    if (sum(a)+sum(b)!=sum(c) or min(c)<0 or
        any(x>y for x,y in zip(a,c)) or any(x<y for x,y in zip(c,c[1:]))):
        return [] if witness else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0; out=[]
    def visit(k):
        nonlocal n
        if k==len(cells):
            n+=1
            if witness: out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; grid[i][j]=t+1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0)
    return out if witness else n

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
cuts=[tuple((m>>j)&1 for j in range(7)) for m in range(128)]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
def part(v): return tuple(sum(v[j:]) for j in range(8))
cost=[sum(z*(z-1)//2 for z in Counter(part(v)).values()) for v in cuts]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

# Cover every orientation of a distinguished side of width <=4. Unlike
# the binary-side slice it may have repeated copies of any fundamental weight.
orient={}
for p in pats:
    for k,a in enumerate(p):
        if a.bit_count()>4: continue
        b,c=p[:k]+p[k+1:]
        orient[a,b,rev[c]]=p
@lru_cache(None)
def matching(a,neg,pos):
    return [(s,(a,neg|s,pos|s)) for s in range(128) if (a,neg|s,pos|s) in orient]
@lru_cache(None)
def profiles(width,size):
    return [v for v in product(range(1,width),repeat=8) if sum(v)==size]

def pareto(V,r):
    d=V.shape[1]; zero=(0,)*d
    if not len(r):
        yield zero; return
    rows={}
    for v,z in zip(V.tolist(),r.tolist()):
        key=tuple(v); rows[key]=max(rows.get(key,0),z)
    if zero in rows: return
    rr=[(v,z,tuple(j for j,k in enumerate(v) if k)) for v,z in rows.items()]
    rr.sort(key=lambda t:(len(t[2]),-t[1],t[0]))
    def walk(x,lock):
        tight=[]
        for v,z,ids in rr:
            slack=sum(v[j]*x[j] for j in ids)-z
            if slack<0:
                choices=[j for j in ids if not lock>>j&1]
                for j in choices:
                    step=(-slack+v[j]-1)//v[j] if len(choices)==1 else 1
                    xx=list(x); xx[j]+=step
                    yield from walk(tuple(xx),lock)
                    lock|=1<<j
                return
            tight.append((v,slack))
        if all(not x[j] or any(sl<v[j] for v,sl in tight) for j in range(d)):
            yield x
    yield from walk(zero,0)

stored=defaultdict(list); seen={}; hit=Counter(); counts=Counter()
removed=Counter(); widths=Counter(); binary=0; no_binary=0; weakest=None; low=[]
WMAX=4
for width in range(2,WMAX+1):
    for js in combinations_with_replacement(range(7),width):
        gap=tuple(js.count(j) for j in range(7))
        a=sum(1<<j for j in set(js))
        lam=part(gap); L=subset@np.array(lam,dtype=np.int16)
        # If b decomposes with a nonzero residual on the distinguished side,
        # it dominates a strict indecomposable already enumerated at smaller
        # width on THIS SAME oriented pattern. With zero residual on this
        # side, the two remaining residuals are a dual pair, which is exactly
        # the coordinatewise Pareto reduction at fixed delta.
        lower=[]
        for g in product(*(range(1,k+1) if k else (0,) for k in gap)):
            if g!=gap: lower.append((g,part(tuple(u-v for u,v in zip(gap,g)))))
        for delta in profiles(width,sum(lam)):
            sd=sorted(delta,reverse=True)
            if any(sum(sd[:j])>=sum(lam[:j]) for j in range(1,8)): continue
            diff=np.diff(np.array(delta,dtype=np.int16))
            neg=sum(1<<j for j,v in enumerate(diff) if v>0)
            pos=sum(1<<j for j,v in enumerate(diff) if v<0)
            choices=matching(a,neg,pos)
            if not choices: continue
            ds=subset@np.array(delta,dtype=np.int16)
            req=np.full(len(U),-30000,dtype=np.int16)
            np.maximum.at(req,ix,1-L[I]+ds[K])
            y0=np.maximum(diff,0)
            req-=U@y0
            for s,o in choices:
                inds=[j for j in range(7) if s>>j&1]
                V=U[:,inds]; rhs=req-V.sum(axis=1,dtype=np.int16); bad=rhs>0
                ybase=y0+np.array(cuts[s],dtype=np.int16)
                for extra in pareto(V[bad],rhs[bad]):
                    y=ybase.copy()
                    if inds: y[inds]+=extra
                    ng=y-diff
                    mu=part(tuple(map(int,y)))
                    nu=tuple(v+z for v,z in zip(mu,delta))
                    yy=tuple(map(int,y)); nn=tuple(map(int,ng))
                    reducible=False
                    for g,left in lower:
                        for gy,gn,gmu,gnu in stored.get((o,g),()):
                            if any(i>j for i,j in zip(gy,yy)) or any(i>j for i,j in zip(gn,nn)): continue
                            m=tuple(v-u for v,u in zip(mu,gmu))
                            n=tuple(v-u for v,u in zip(nu,gnu))
                            if lr(m,left,n,1):
                                reducible=True; break
                        if reducible: break
                    if reducible:
                        removed[width]+=1; continue
                    assert (L[I]+(subset@mu)[J]-(subset@nu)[K]).min()>=1
                    stored[o,gap].append((yy,nn,mu,nu))
                    sides=(bytes(gap),bytes(yy),bytes(reversed(nn)))
                    key=min(b''.join(sorted(sides)),b''.join(sorted(v[::-1] for v in sides)))
                    if key in seen: continue
                    tr=(mu,lam,nu); n=lr(*tr); p=orient[o]; seen[key]=n
                    hit[p]+=1; counts[n]+=1; widths[min(map(sum,sides))]+=1
                    if any(max(v)<=1 and sum(v)<=4 for v in sides): binary+=1
                    if all(max(v)>1 for v in sides): no_binary+=1
                    if weakest is None or n<weakest[0]: weakest=(n,p,tr)
                    if n<4: low.append((p,tr,n))
    print("finished all distinguished widths through",width,"generator orbits",len(seen),
          "pattern orbits hit",len(hit),"seconds",round(time.monotonic()-start,1),flush=True)

assert binary==12298,("independent binary-slice cross-check",binary)
print("COMPLETE degree-one basis slice: at least one normalized invariant side of width <=4;",
      "no bound on either other width")
print("generator orbits by minimum width",sorted(widths.items()),
      "globally nonbinary on every side",no_binary)
print("oriented fixed-weight Pareto points excluded by smaller-width strict summand",sorted(removed.items()))
print("capped coefficients (10 means >=10)",sorted(counts.items()),"below four",len(low),low[:10])
print("weakest",weakest,"witnesses",lr(*weakest[2],cap=4,witness=True))
print("elapsed",round(time.monotonic()-start,1))
```
