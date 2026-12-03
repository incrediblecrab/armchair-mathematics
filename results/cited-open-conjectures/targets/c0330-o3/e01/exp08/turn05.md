```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# F is a path or cycle of nonempty bags, each inducing an arbitrary linear
# forest. Consecutive bags are completely joined. Add t disjoint K2s and
# arbitrarily many isolates. Isolates shift h and s equally; omit them here.
# Put c=alpha(F)-s in {1,2,3}. The repaired cross-edge clique gives s
# independent vertices outside its two closed neighborhoods. Adding an
# independent set in either endpoint bag shows that its alpha is at most c.

def f(m):
    return m*(m-1)//2-(m+3*(m%2))//2

def partitions(x,lo=1):
    if not x:
        yield ()
    for i in range(lo,x+1):
        for p in partitions(x-i,i):
            yield (i,)+p

# Each P_j contributes ceil(j/2) to bag independence; order <=6.
types = sorted(p for n in range(1,7) for p in partitions(n)
               if sum((j+1)//2 for j in p)<=3)
def bag_graph(p):
    N=[0]*sum(p)
    start=0
    for j in p:
        for i in range(start,start+j-1):
            N[i] |= 1<<(i+1)
            N[i+1] |= 1<<i
        start+=j
    return tuple(N)

def independence(N):
    @lru_cache(None)
    def a(mask):
        if not mask:
            return 0
        x=mask&-mask
        return max(a(mask^x),1+a(mask&~(x|N[x.bit_length()-1])))
    return a

A=[]; W=[]; J=[]; D=[]
for p in types:
    N=bag_graph(p)
    full=(1<<len(N))-1
    alpha=independence(N)
    A.append(alpha(full))
    W.append(len(N))
    J.append(sum(i-1 for i in p))
    # Minimum residual alpha over all internal edge types in the bag.
    D.append(min((alpha(full&~(N[i]|N[j]|(1<<i)|(1<<j)))
                  for i,j in combinations(range(len(N)),2) if N[i]>>j&1),
                 default=100))
A,W,J,D=(np.array(q,dtype=np.int16) for q in (A,W,J,D))
options={a:np.flatnonzero(A==a).tolist() for a in range(1,4)}

def links(b,cyc):
    return [(i,i+1) for i in range(b-1)]+([(b-1,0)] if cyc else [])

def orbit(q,cyc):
    for v in (q,q[::-1]):
        for i in range(len(v) if cyc else 1):
            yield v[i:]+v[:i]

def profile(N):
    # Exact maxima for independent, <=1 edge, and P4-embeddable
    # nonisolated part. Every allowed 3- or 4-vertex nonisolated part
    # is spanned by the endpoints of two distinct edges.
    full=(1<<len(N))-1
    al=independence(N)
    a=al(full)
    b=h=a
    E=[]
    for i,j in combinations(range(len(N)),2):
        if N[i]>>j&1:
            xy=(1<<i)|(1<<j)
            rem=full&~(xy|N[i]|N[j])
            E.append((i,j,xy,rem))
            b=max(b,2+al(rem))
    h=b
    for (i,j,xy,r),(_,__,uv,t) in combinations(E,2):
        if xy&uv:
            if N[(xy&~uv).bit_length()-1]&(uv&~xy):
                continue  # triangle
            size=3
        else:
            if (N[i]&uv).bit_count()+(N[j]&uv).bit_count()>1:
                continue  # neither a matching nor P4
            size=4
        h=max(h,size+al(r&t))
        if h==a+2:
            break
    return a,b,h

class Core:
    def __init__(self,ids,cyc):
        self.N=[]
        bags=[]
        n=0
        for j in ids:
            Q=bag_graph(types[j])
            bags.append(range(n,n+len(Q)))
            self.N.extend(x<<n for x in Q)
            n+=len(Q)
        for i,j in links(len(ids),cyc):
            for u in bags[i]:
                for v in bags[j]:
                    self.N[u]|=1<<v
                    self.N[v]|=1<<u
        self.p=profile(self.N)
        self.edges=[(i,j) for i,j in combinations(range(n),2) if self.N[i]>>j&1]
        self.repaired={}
    def after(self,e):
        if e not in self.repaired:
            u,v=e
            N=self.N.copy()
            N[u]^=1<<v
            N[v]^=1<<u
            self.repaired[e]=profile(N)
        return self.repaired[e]

def ht(p,t):
    a,b,h=p
    return max([h+t]+([b+t+1] if t else [])+([a+t+2] if t>=2 else []))

def short(b,cyc):
    E=links(b,cyc)
    nb=[0]*b
    for i,j in E:
        nb[i]|=1<<j
        nb[j]|=1<<i
    full=(1<<b)-1
    cores={}
    seen=set()
    counts=Counter()
    for a in product((1,2,3),repeat=b):
        if a!=min(orbit(a,cyc)):
            continue
        @lru_cache(None)
        def val(mask):
            if not mask:
                return 0
            x=mask&-mask
            i=x.bit_length()-1
            return max(val(mask^x),a[i]+val(mask&~(nb[i]|x)))
        ac=val(full)
        cmin=max(ac-val(full&~((1<<i)|(1<<j)|nb[i]|nb[j])) for i,j in E)
        if cmin>3:
            continue
        Z=np.array(list(product(*(options[i] for i in a))),dtype=np.int16)
        orders=W[Z]
        n=orders.sum(axis=1)
        ef=J[Z].sum(axis=1)+sum(orders[:,i]*orders[:,j] for i,j in E)
        cm=np.full(len(Z),max(1,cmin),dtype=np.int16)
        for i in range(b):
            outside=val(full&~((1<<i)|nb[i]))
            cm=np.maximum(cm,ac-outside-D[Z[:,i]])
        for c in range(max(1,cmin),4):
            t=0
            while True:
                m=n-ac+c+t
                take=(cm<=c)&(m>=4)&(ef+t>f(m))
                # Beyond m=4, adding a K2 increases f by at least 2
                # but adds just one edge. No cutoff on matching size.
                if not take.any() and not ((cm<=c)&(m<4)).any():
                    break
                for j in np.flatnonzero(take):
                    ids=min(orbit(tuple(map(int,Z[j])),cyc))
                    key=(ids,c,t)
                    if key in seen:
                        continue
                    seen.add(key)
                    counts['dense and clique-compatible']+=1
                    if ids not in cores:
                        cores[ids]=Core(ids,cyc)
                    core=cores[ids]
                    h=ht(core.p,t)
                    assert core.p[0]==ac and len(core.edges)==ef[j]
                    if h!=ac+t+3-c:
                        continue
                    counts['also correct h']+=1
                    if t and ht(core.p,t-1)+2!=h+1:
                        continue
                    if not all(ht(core.after(e),t)==h+1 for e in core.edges):
                        continue
                    counts['saturated']+=1
                    pad=max(0,7-h)
                    print("COUNTEREXAMPLE:",("cycle" if cyc else "path"),
                          "bag path orders",[types[q] for q in ids],
                          "disjoint K2s",t,"extra isolates",pad,"n,s,m,h,ef,gap",
                          (int(n[j])+2*t+pad,h+pad-3,int(m[j]),h+pad,
                           int(ef[j])+t,int(ef[j]+t-f(m[j]))),
                          "core-edge h_after",[ht(core.after(e),t)+pad for e in core.edges],
                          flush=True)
                    return True
                t+=1
    print(("C" if cyc else "P")+str(b),"linear-forest bags + matching",dict(counts),
          "distinct expanded cores checked",len(cores),flush=True)
    return False

# Long-template reduction: start with a maximum independent set in each
# bag. Restore other bag vertices one at a time, keeping c, each bag
# alpha, and thus s fixed. The cross-edge clique bound continues to hold:
# its residual independence depends only on the alphas of the outside bags.
# For b>=6, for every site i choose a neighbor j with (i) a neighbor z
# outside N[i] and (ii) an adjacent pair outside N[i] U N[j]. Thus at
# least two vertices beyond N[v] cannot count toward the s independent
# vertices for edge vu, v in i, u in j: a vertex at z and a vertex of
# the outside pair. Therefore deg(v)<=m-3. Restoring v cannot increase
# the gap because f(m)-f(m-1)>=m-3. On a path, copies of the six-site
# path cover all sites and supply these witnesses. On a cycle b>=6 the
# residual is a path of b-4>=2 sites. Adding disjoint K2s likewise cannot
# improve a positive gap (base m>=4 from a matching of size three).
for cyc in (False,True):
    for b in range(6,18):
        E=links(b,cyc)
        N=[{i} for i in range(b)]
        for i,j in E:
            N[i].add(j); N[j].add(i)
        assert all(any(N[j]-N[i] and any(not ({u,v}&(N[i]|N[j])) for u,v in E)
                       for j in N[i]-{i}) for i in range(b))

# Turn 2 enumerated the independent-bag cores even before enforcing
# the true h. For b>=6 the only strictly dense clique-compatible core
# was the unit C7. Its only possible c is 1, for m=5. Check every
# first bag enlargement at fixed alpha there (the new vertex must
# complete a K2 in its bag), and a first extra matching edge.
unit=types.index((1,))
double=types.index((2,))
q=(unit,)*7
base=Core(q,True)
print("C7 exception: h, deletion maxima, gap",base.p[2],
      [base.after(e)[2] for e in base.edges],len(base.edges)-f(5),
      "gaps after first bag enlargement or K2",
      [len(Core(q[:i]+(double,)+q[i+1:],True).edges)-f(6) for i in range(7)],
      len(base.edges)+1-f(6),flush=True)

for b,cyc in [(b,cyc) for b in range(2,6) for cyc in (False,True) if b>=3 or not cyc]:
    if short(b,cyc):
        break
```
