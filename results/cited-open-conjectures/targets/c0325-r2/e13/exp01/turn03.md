```python
from math import comb
from functools import lru_cache
from collections import Counter
from itertools import combinations
import numpy as np

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def parts(n,k):
    if not n:
        yield ()
    for i in range(min(n,k),0,-1):
        for p in parts(n-i,i):
            yield (i,)+p

@lru_cache(None)
def crossings(p,k):
    if k <= 2:
        return ((2,)*p,) if k==2 or p==0 else ()
    w=C(k,2)
    return tuple((k,)*j+q for j in range(p//w+1) for q in crossings(p-j*w,k-1))

def halves(n,m):
    for d in parts(n,min(n-1,m-2)):
        p=C(n,2)-sum(C(k,2) for k in d)
        for f in crossings(p,min(len(d),n-1,m-1)):
            if len(f)<m or sum(f)>n*(m-2): continue
            ks=sorted((k for k in d+f if k>=3),reverse=True)
            if any(sum(ks[:t])-C(t,2)>n for t in range(2,len(ks)+1)): continue
            # At a k-fold finite vertex at most one line of each direction
            # occurs; lines of a fixed direction meet its members in distinct
            # vertices unless incident with it themselves.
            if any(sum(max(0,k-n+u) for k in f)>u*(m-2) for u in d): continue
            yield d,f

def pairs(a,b):
    qs=[(r,s,h) for r in range(a+1) for s in range(b+1) for h in (0,1)
        if r+s+h>=2]
    qs.sort(key=lambda t:(-sum(t),-t[2]))
    total=np.array([3*C(a,r)*C(b,s) for r,s,h in qs],dtype='int64')
    @lru_cache(None)
    def w(i,j,e):
        return np.array([sum(C(i,u)*C(a-i,r-u)*C(j,v)*C(b-j,s-v)*
                         (3-k+(r+s+h)*(k==r+s+h))
                         for u in range(max(0,r-a+i),min(i,r)+1)
                         for v in range(max(0,s-b+j),min(j,s)+1)
                         if (k:=u+v+h*e)>=2) for r,s,h in qs],dtype='int64')
    z=w(1,1,0)
    def tab(n,m,red):
        ps=[]; rows=[]
        mono=[i for i,(r,s,h) in enumerate(qs) if (s if red else r)==0]
        def W(k,l,h):
            return w(k,l,h) if red else w(l,k,h)
        for d,f in halves(n,m):
            row=sum(v*W(k,0,1) for k,v in Counter(d).items())+sum(
                v*(W(k,1,0)-k*z) for k,v in Counter(f).items())
            if np.all(row[mono]>=total[mono]):
                ps.append((d,f)); rows.append(row)
        return ps,np.array(rows)
    R,A=tab(a,b,1); B,D=tab(b,a,0)
    if not R or not B: return []
    rhs=total-a*b*z
    both=[i for i,(r,s,h) in enumerate(qs) if r and s]
    uses=np.array([sum(f) for d,f in B])
    ans=[]
    for p,row in zip(R,A):
        ix=np.flatnonzero(uses<=a*b-sum(p[1]))
        for i in both:
            ix=ix[D[ix,i]>=rhs[i]-row[i]]
            if not len(ix): break
        ans.extend((p,B[j]) for j in ix)
    return ans

@lru_cache(None)
def skeletons(p,m):
    # Enumerate finite vertices of multiplicity >=3.  Directions already
    # cover the parallel pairs; every remaining pair is a finite double.
    # A tuple of masks records each line's membership in previously placed
    # multiple vertices. Sort lines in each direction and equivalent directions.
    d,f=p
    n=sum(d)
    ks=tuple(k for k in f if k>2)
    def norm(groups):
        return tuple(sorted(tuple(sorted(g)) for g in groups))
    start=norm([(0,)*k for k in d])
    states={start}
    savings=[0]*(1<<len(ks)) if len(ks)<18 else None
    if savings is not None:
        for i in range(1,len(savings)):
            bit=i&-i
            savings[i]=savings[i-bit]+ks[bit.bit_length()-1]-2
    def saved(x):
        return savings[x] if savings is not None else sum(k-2 for i,k in enumerate(ks) if x>>i&1)
    for t,k in enumerate(ks):
        after=set()
        bit=1<<t
        rem=sum(l-2 for l in ks[t+1:])
        for gs in states:
            opts=[tuple(sorted(set(g))) for g in gs]
            for ix in combinations(range(len(gs)),k):
                # Permuting identical direction groups changes no skeleton.
                if any(i and gs[i-1]==gs[i] and i-1 not in ix for i in ix): continue
                new=list(gs)
                def choose(j,used):
                    if j==k:
                        if any(n-len(g)-saved(x)-rem>m-2 for g in new for x in g): return
                        after.add(norm(new))
                        return
                    i=ix[j]
                    for x in opts[i]:
                        if x&used: continue
                        g=list(gs[i]); g[g.index(x)]|=bit; new[i]=tuple(g)
                        choose(j+1,used|x)
                    new[i]=gs[i]
                choose(0,0)
        states=after
        if not states: break
    budgets=set()
    for gs in states:
        # Distinct same-colour finite vertices on this line consume this
        # many distinct opposite lines, leaving capacity for opposite crossings.
        cap=tuple(sorted(m-(n-len(g)-saved(x)) for g in gs for x in g))
        if min(cap)>=2: budgets.add(cap)
    return tuple(sorted(budgets))

@lru_cache(None)
def fits(f,cap):
    # Assign every finite crossing a witness, with each opposite line
    # witnessing at least one and total incidences not exceeding its capacity.
    if len(f)<len(cap) or sum(f)>sum(cap): return False
    @lru_cache(None)
    def rec(i,bins):
        if i==len(f): return all(hit for c,hit in bins)
        if len(f)-i<sum(not hit for c,hit in bins): return False
        for j,(c,hit) in enumerate(bins):
            if c<f[i] or (j and bins[j-1]==bins[j]): continue
            a=list(bins); a[j]=(c-f[i],True)
            if rec(i+1,tuple(sorted(a))): return True
        return False
    return rec(0,tuple((c,False) for c in cap))

for b in range(7,15):
    ps=pairs(7,b)
    print("b",b,"after clique bounds and averaged Melchior",len(ps),flush=True)
    redok=[(r,s) for r,s in ps if any(fits(s[1],cap) for cap in skeletons(r,b))]
    print("  after red skeleton and witness packing",len(redok),
          "blue skeletons to inspect",len({s for r,s in redok}),flush=True)
    good=[(r,s) for r,s in redok if any(fits(r[1],cap) for cap in skeletons(s,7))]
    print("  after both skeletons and packings",len(good),
          "used red/blue profiles",len({r for r,s in good}),len({s for r,s in good}),
          "finite crossing counts",sorted(Counter((len(r[1]),len(s[1])) for r,s in good).items()),
          flush=True)
    if good: print("  example",good[0],flush=True)
```


