```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import defaultdict, deque
from itertools import product
from time import monotonic

P = 2470802868028531
start = monotonic()

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def layer(r,d):
    x = max(21,r-10)-d
    return x,r-x

def threshold(x,y,X,Y):
    return max(42-x-X,y+Y-20)

pw = {(X,Y):C(30,X)*C(32,Y) for X in range(21,31) for Y in range(11)}
assert sum(pw.values()) == P

# First certificate, not requiring a common witness cut or even shiftedness:
# inside the two complementary defect sets of a product mask, sample two
# mutually disjoint outsider defect pairs, each uniform in its layer.
# They cannot both belong to the family. Either one forces this deletion.
def double_bound(rs):
    weights = defaultdict(int)
    for r in rs:
        x,y = layer(r,1)
        if not (0<=x<=30 and 0<=y<=32):
            continue
        js = frozenset((X,Y) for X,Y in pw if threshold(x,y,X,Y)>0)
        assert js and all(X>=2*(30-x) and 32-Y>=2*y for X,Y in js)
        weights[js] += C(30,x)*C(32,y)
    # Exact fractional packing ratio (Hall), grouping identical neighborhoods.
    groups = list(weights)
    result = Fraction(0)
    for mask in range(1,1<<len(groups)):
        g = [a for i,a in enumerate(groups) if mask>>i&1]
        result = max(result,Fraction(sum(weights[a] for a in g),
                                     2*sum(pw[j] for j in frozenset.union(*g))))
    return result

for a,b in [(29,29),(30,30),(31,31),(32,32),(33,33),(29,30),(32,33),(29,33)]:
    print("unrestricted miss-one ranks",a,b,"add/delete <=",double_bound(range(a,b+1)))
print("maximal certified miss-one rank intervals:",
      [(a,b) for a in range(20,42) for b in range(a,42)
       if double_bound(range(a,b+1))<=1
       and (a==20 or double_bound(range(a-1,b+1))>1)
       and (b==41 or double_bound(range(a,b+2))>1)],flush=True)

# Stronger path certificate. Classify each arm by its endpoint s and its
# exact maximum m=max_j(2h_j-j). Unlike a checkpoint restriction, these
# classes include every actual mask in the requested layers.
@cache
def classes(n,s):
    out = {m:C(n,s-m)-C(n,s-m-1) for m in range(max(0,2*s-n),s+1)}
    assert sum(out.values())==C(n,s)
    return out

@cache
def transitions(n,s,m):
    @cache
    def count(k,h,hit):
        if 2*h-k>m or h>s or h+n-k<s:
            return 0
        if k==n:
            return int(h==s and hit)
        return sum(count(k+1,h+b,hit or 2*(h+b)-k-1==m) for b in (0,1))
    first = m==0
    assert count(0,0,first)==classes(n,s)[m]
    states = {(0,first)}
    out = {}
    for k in range(n):
        nxt = set()
        for h,hit in states:
            uhit = hit or 2*h+1-k==m
            up = count(k+1,h+1,uhit)
            total = count(k,h,hit)
            out.setdefault((k,h),[]).append((hit,up,total))
            if up:
                nxt.add((h+1,uhit))
            if total>up:
                nxt.add((h,hit or 2*h-k-1==m))
        states = nxt
    count.cache_clear()
    return out

@cache
def forward(n,s,m,t,M,e):
    # Shared-uniform step coupling. The only risky state is a meeting
    # h_target = h_source-e. Check up-step probabilities by cross products.
    a,b = transitions(n,s,m),transitions(n,t,M)
    for (k,h),src in a.items():
        tgt = b.get((k,h-e))
        if tgt:
            for hit,u,N in src:
                for hit2,v,D in tgt:
                    if hit and not hit2 and M==m-2*e:
                        continue
                    if u*D>v*N:
                        return False
    return True

@cache
def dominates(n,s,m,t,M,e):
    if t<s-e or M<m-2*e:
        return False
    # Same chain in the standard symmetric-chain decomposition: its
    # minimum rank is s-m, and every higher member contains the lower.
    if s-m==t-M and t>=s:
        return True
    if forward(n,s,m,t,M,e):
        return True
    # Reverse and complement both words; the allowed prefix lag changes.
    return forward(n,n-s,m+n-2*s,n-t,M+n-2*t,e+t-s)

@cache
def targets(n,s,m,t,e):
    return tuple(M for M in classes(n,t) if dominates(n,s,m,t,M,e))

def path_test(layers):
    # A product complementary-defect path dominating the outsider's two
    # arms with lag e=tcrit-1 fails the common-cut test. A coupling of the
    # two uniform profile classes therefore sends every chosen fraction
    # of an outsider class into at least that fraction of product deletions.
    src,sink = 0,1
    adj = [[],[]]
    to,res = [],[]
    def node():
        adj.append([])
        return len(adj)-1
    def edge(i,j,c):
        k = len(to)
        adj[i].append(k)
        adj[j].append(k+1)
        to.extend((j,i))
        res.extend((c,0))
    sinks = {}
    total = num = 0
    for r,d in layers:
        x,y = layer(r,d)
        a,b = 30-x,y
        rows = [(X,Y,threshold(x,y,X,Y)-1) for X,Y in pw if threshold(x,y,X,Y)>0]
        for (m,w),(v,z) in product(classes(30,a).items(),classes(32,b).items()):
            if max(m,v)<2*d:
                continue
            i = node()
            val = w*z
            edge(src,i,val)
            total += val
            num += 1
            for X,Y,e in rows:
                for M,V in product(targets(30,a,m,X,e),targets(32,b,v,32-Y,e)):
                    key = X,Y,M,V
                    j = sinks.get(key)
                    if j is None:
                        j = sinks[key] = node()
                        edge(j,sink,classes(30,X)[M]*classes(32,32-Y)[V])
                    edge(i,j,val)
    flow = 0
    while flow<total:
        lev = [-1]*len(adj)
        lev[src] = 0
        q = deque([src])
        while q:
            i = q.popleft()
            if 0<=lev[sink]<=lev[i]:
                continue
            for k in adj[i]:
                j = to[k]
                if res[k] and lev[j]<0:
                    lev[j]=lev[i]+1
                    q.append(j)
        if lev[sink]<0:
            break
        ptr = [0]*len(adj)
        def send(i,v):
            if i==sink:
                return v
            while ptr[i]<len(adj[i]):
                k = adj[i][ptr[i]]
                j = to[k]
                if res[k] and lev[j]==lev[i]+1:
                    h = send(j,min(v,res[k]))
                    if h:
                        res[k]-=h
                        res[k^1]+=h
                        return h
                ptr[i]+=1
            return 0
        while (v:=send(src,total-flow)):
            flow+=v
    print("actual outsider layers (rank,miss)",layers,"self-compatible weight",total,
          "types",num,"exact flow",flow,"net upper bound",total-flow,
          "elapsed",round(monotonic()-start,1),flush=True)

tests = [[(31,d)] for d in (1,2)]
tests += [[(r,1),(r,2)] for r in (31,30,32,29,33)]
tests += [[(r,d) for r in rs for d in (1,2)]
          for rs in ((29,30),(32,33),(30,31),(31,32))]
for t in tests:
    if monotonic()-start>210:
        break
    path_test(t)
```
