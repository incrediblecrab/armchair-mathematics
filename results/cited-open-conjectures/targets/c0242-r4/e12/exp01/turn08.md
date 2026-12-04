```python
from math import comb, isqrt
from time import monotonic
from collections import Counter
import numpy as np

# Condition the same joins on a lower bound for the first occupied shell.
# A prime near (n-s)/2 sees both the unknown outer shells and a central
# block. Do not ignore that prime: first compress its central block using
# all ties/zeros already proved by smaller joins.
def rows(n):
    N = n-3
    h = n//2+1
    out = []
    for p in range(2,n+1):
        if any(p%i==0 for i in range(2,isqrt(p)+1)):
            continue
        ii = np.array([0], dtype=np.int32)
        vv = np.array([1], dtype=np.int64)
        a,base = N,1
        while a:
            r = a%p
            a //= p
            v = [1]
            for i in range(1,r+1):
                v.append(v[-1]*(r-i+1)*pow(i,-1,p)%p)
            ii = (ii[None,:]+base*np.arange(r+1,dtype=np.int32)[:,None]).ravel()
            vv = ((vv[None,:]*np.asarray(v,dtype=np.int64)[:,None])%p).ravel()
            base *= p
        vv *= 1-2*(ii%2)
        A = np.zeros((2,h),dtype=np.int32)
        for j in (0,1):
            k = ii+j
            np.add.at(A[j],np.minimum(k,n-k),vv.astype(np.int32))
        A %= p
        ix = np.flatnonzero(np.any(A,axis=0)).astype(np.int32)
        out.append((p,ix,A[0,ix],A[1,ix]))
    return out

class Ties:
    def __init__(self,h,s,central):
        self.h = h
        self.par = np.arange(h+1,dtype=np.int32)
        self.par[:s] = h
        self.par[central:h] = h
    def resolve(self):
        while True:
            p = self.par[self.par]
            if np.array_equal(self.par,p):
                return
            self.par = p
    def tie(self,i,j):
        while i!=self.par[i]:
            i = int(self.par[i])
        while j!=self.par[j]:
            j = int(self.par[j])
        if i==j:
            return 0
        if j==self.h or (i!=self.h and j<i):
            i,j = j,i
        self.par[j] = i
        return 1

def keys(cs,p,sgn):
    # Signed ternary sums with digits 0,1,2; both residues are canonical.
    out = 0
    for j in range(2):
        a = np.empty(3**len(cs),dtype=np.int32)
        a[0] = 0
        k = 1
        for c in cs:
            u = (int(c[j])*sgn)%p
            a[k:2*k] = a[:k]+u
            a[2*k:3*k] = a[:k]+2*u
            k *= 3
        out = out*p+(a%p)
    return out

def implications(C,p,cap=8000):
    k = len(C)//2
    A,B = keys(C[:k],p,1),keys(C[k:],p,-1)
    order = np.argsort(A)
    A = A[order]
    lo = np.searchsorted(A,B)
    ok = np.flatnonzero(A[np.minimum(lo,len(A)-1)]==B)
    hi = np.searchsorted(A,B[ok],"right")
    total = int(np.sum(hi-lo[ok]))
    assert total>=1
    if total<=cap:
        l = np.concatenate([order[x:y] for x,y in zip(lo[ok],hi)])
        r = np.repeat(ok,hi-lo[ok])
        halves = [(np.asarray(l,dtype=np.int64)+3**k*r,len(C),0)]
    else:
        # Even with many colliding pairs, the projections onto either
        # half are available exactly, without materializing the cross product.
        active = np.zeros(len(A)+1,dtype=np.int32)
        np.add.at(active,lo[ok],1)
        np.add.at(active,hi,-1)
        halves = [(order[np.cumsum(active[:-1])>0],k,0),(ok,len(C)-k,k)]
    eq = []
    for a,width,offset in halves:
        seen = {}
        for j in range(width):
            dig = (a%3).astype(np.uint8)
            a = a//3
            if not np.any(dig):
                eq.append((j+offset,-1))
            else:
                key = dig.tobytes()
                if key in seen:
                    eq.append((j+offset,seen[key]))
                else:
                    seen[key] = j+offset
    return total,eq

def closure(n,s,central,rs,lim,stop):
    h = n//2+1
    R = Ties(h,s,central)
    seen = set()
    counts = Counter()
    wins = []
    while monotonic()<stop:
        R.resolve()
        tasks = []
        active = R.par[:h]!=h
        for p,ix,u,v in rs:
            b = active[ix]
            raw = int(np.count_nonzero(b))
            if not raw or raw>lim+90:
                continue
            roots = R.par[ix[b]]
            uniq,inv = np.unique(roots,return_inverse=True)
            a = np.zeros((len(uniq),2),dtype=np.int32)
            np.add.at(a[:,0],inv,u[b])
            np.add.at(a[:,1],inv,v[b])
            a %= p
            # Also use scalar projections if they remove enough extra roots.
            for proj in (0,1,2,3):
                if proj==0:
                    c = a
                else:
                    j = (a[:,0],a[:,1],(a[:,0]-a[:,1])%p)[proj-1]
                    c = np.column_stack((j,np.zeros(len(j),dtype=np.int32)))
                keep = np.any(c,axis=1)
                K = np.count_nonzero(keep)
                if not 0<K<=lim or (proj and K>=np.count_nonzero(np.any(a,axis=1))-2):
                    continue
                roots1 = uniq[keep]
                cs = c[keep]
                key = (p,proj,roots1.tobytes(),cs.tobytes())
                if key in seen:
                    continue
                tasks.append((K,p,proj,roots1,cs,key))
        changed = 0
        for K,p,proj,ids,cs,key in sorted(tasks,key=lambda x:(x[0],x[2],-x[1])):
            if monotonic()>stop:
                break
            if any(R.par[i]!=i for i in ids):
                continue
            seen.add(key)
            total,rel = implications(cs,p)
            counts["joins"] += 1
            added = sum(R.tie(int(ids[i]),h if j<0 else int(ids[j])) for i,j in rel)
            if added:
                changed += added
                counts["ties"] += added
                if len(wins)<12:
                    wins.append((p,K,total,added))
        if not changed:
            break
    R.resolve()
    return R,counts,wins

# Validate the inferred relations (including the high-multiplicity path)
# against all full integer shifted-row residues on two small odd grids.
from itertools import product
for n,s in ((15,2),(21,4)):
    rs = rows(n)
    h = n//2+1
    for p,ix,u,v in rs:
        C = list(zip(u.tolist(),v.tolist()))
        if len(C)>9:
            continue
        count,eq = implications(C,p,cap=2)
        ref = []
        for ds in product(range(3),repeat=len(ix)):
            w = dict(zip(ix,ds))
            if all(sum((-1)**k*comb(n-3,k)*w.get(min(k+j,n-k-j),0)
                       for k in range(n-2))%p==0 for j in (0,1)):
                ref.append(ds)
        assert count==len(ref) and all(all(x[i]==(0 if j<0 else x[j])
                                           for i,j in eq) for x in ref)
    print("folded two-shift join control",n,flush=True)

n = 8225
rs = rows(n)
groups = [(233,237),(437,441),(815,815),(833,833),(943,947),(1279,1283),
          (1705,1709),(2245,2247),(2447,2451),(2603,2609),(2669,2669),
          (2845,2849),(3079,3082),(3365,3369),(3899,3903),(4099,4101)]
start = monotonic()
left = []
for s,e in groups:
    # Depths >=4073 were already proved zero by the conditional 4111-series
    # joins. No assumptions about the noncentral, nonprefix shells.
    if s>=4073:
        print("central fixed interval excludes",s,e,flush=True)
        continue
    R,c,wins = closure(n,s,4073,rs,23,min(start+225,monotonic()+13))
    rem = [d for d in range(s,e+1) if R.par[d]!=R.h]
    left += rem
    alive = np.flatnonzero(R.par[:R.h]!=R.h)
    print("minimum range",s,e,"still possible",rem,"first/last unforced",
          (int(alive[0]),int(alive[-1])) if len(alive) else None,
          "unknown ternary groups",len(np.unique(R.par[alive])),
          "counts",dict(c),"sample implications (p,arity,matches,ties)",wins[:6],
          flush=True)
print("remaining first occupied depths after folded joins",left,
      "count",len(left),"seconds",round(monotonic()-start,2),flush=True)
```
