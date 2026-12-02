```python
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, lcm, prod

def nested_gamma(a, b):
    cap = (a, b-a, 15-b)
    ranks = {}
    for u in product(*(range(c+1) for c in cap)):
        i,j,k = (c-v for c,v in zip(cap,u))
        ranks[u] = sum(u) + min(3, 2+k, 1+j+k, i+j+k) - 3
    flats = sorted((u for u in ranks if all(
        ranks[u[:j]+(u[j]+1,)+u[j+1:]] > ranks[u]
        for j in range(3) if u[j]<cap[j])), key=ranks.get, reverse=True)
    H = {}
    for u in flats:
        d = 12-ranks[u]
        h = [0]*d + [(-1)**d]
        for v,hv in H.items():
            if all(i<=j for i,j in zip(u,v)):
                g = ranks[v]-ranks[u]
                m = -(-1)**g * prod(comb(c-i,j-i) for c,i,j in zip(cap,u,v))
                for j,t in enumerate(hv):
                    for k in range(g+1):
                        h[j+k] += m*t
        H[u] = h
    h = H[flats[-1]]
    assert len(h)==13 and h[-1]==0 and h[:-1]==h[:-1][::-1]
    G = []
    for j in range(6):
        G.append(h[j]-sum(G[i]*comb(11-2*i,j-i) for i in range(j)))
    return G

def flags(s, lines):
    f = Counter()
    def add(S, sign):
        b = sum(s[i] for i in S)
        for i in S:
            f[s[i],b] += sign
    for p in combinations(range(len(s)),2):
        add(p,1)
    for S in lines:
        for p in combinations(S,2):
            add(p,-1)
        add(S,1)
    return +f

C = {}
for a in range(1,14):
    for b in range(a+1,15):
        f = flags((a,)+(1,)*(15-a), [tuple(range(b-a+1))])
        m = f.pop((a,b))
        g = nested_gamma(a,b)
        C[a,b] = tuple(Fraction(x-sum(z*C[key][i] for key,z in f.items()),m)
                       for i,x in enumerate(g))
D = lcm(*(x.denominator for v in C.values() for x in v))
W = {k:tuple(int(x*D) for x in v) for k,v in C.items()}
assert len(W)==91 and D==360360

def signed(g):
    return (g[0],) + tuple((-1)**i*sum((-1)**j*q**(5-j)*x for j,x in enumerate(g))
                          for i,q in enumerate((400,30,6,1),1)) + (g[5],)

def divD(g):
    assert all(v%D==0 for v in g)
    return tuple(v//D for v in g)

def parts(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for rest in parts(n-i,i):
            yield (i,)+rest

def model(s):
    k = len(s)
    a = tuple(sorted(set(s)))
    h = tuple(s.count(x) for x in a)
    pairs = tuple((i,j) for i,j in combinations_with_replacement(range(len(a)),2)
                  if i!=j or h[i]>=2)
    def pc(t):
        return tuple(t[i]*t[j] if i!=j else comb(t[i],2) for i,j in pairs)
    cap = pc(h)
    pw = [[W[a[i],a[i]+a[j]][v]+W[a[j],a[i]+a[j]][v] for v in range(6)]
          for i,j in pairs]
    def pg(p):
        return tuple(sum(c*w[v] for c,w in zip(p,pw)) for v in range(6))
    base = divD(pg(cap))
    lines = []
    for t in product(*(range(hi+1) for hi in h)):
        size = sum(t)
        if not 3<=size<k:
            continue
        b = sum(x*y for x,y in zip(a,t))
        p = pc(t)
        pairg = pg(p)
        loss = divD(tuple(pairg[v]-sum(c*W[x,b][v] for x,c in zip(a,t) if c)
                          for v in range(6)))
        lines.append((t,size,p,loss,signed(loss)))
    return h,cap,base,lines

L = lcm(*(comb(t,2) for t in range(3,15)))
def longest_bounds(M):
    h,cap,base,lines = M
    best = [max([0]+[l[4][j] for l in lines]) for j in range(6)]
    upper = best.copy()
    unresolved = [0]*6
    for t,sz,p,g,val in lines:
        rem = tuple(c-u for c,u in zip(cap,p))
        density = [[0]*6 for _ in cap]
        for u,uz,up,ug,uv in lines:
            if uz>sz or uz>sum(h)-sz+1:
                continue
            if sum(max(0,c+d-e) for c,d,e in zip(t,u,h))>1:
                continue
            if any(d>c for d,c in zip(up,rem)):
                continue
            v = [x*(L//comb(uz,2)) for x in uv]
            for i,c in enumerate(up):
                if c:
                    density[i] = list(map(max,density[i],v))
        for j in range(6):
            ub = val[j]+sum(c*d[j] for c,d in zip(rem,density))//L
            upper[j] = max(upper[j],ub)
            unresolved[j] += (ub>best[j])
    return best,upper,unresolved

stats = Counter()
low = [None]*6
attained = [None]*6
pending = {}
ntypes = 0
for s in parts(15):
    if len(s)<3:
        continue
    M = model(s)
    ntypes += len(M[-1])
    b,u,z = longest_bounds(M)
    ev = signed(M[2])
    stats["n"] += 1
    stats["all_exact"] += (u==b)
    stats["all_positive"] += all(x<y for x,y in zip(u,ev))
    for j in range(6):
        stats["exact",j] += (u[j]==b[j])
        stats["positive",j] += (u[j]<ev[j])
        stats["branches",j] += z[j]
        item = ev[j]-u[j],s
        if low[j] is None or item<low[j]:
            low[j] = item
        item = ev[j]-b[j],s
        if attained[j] is None or item<attained[j]:
            attained[j] = item
        if u[j]>b[j]:
            pending.setdefault(len(s), Counter())[j] += 1
print("partitions, line types, all optima exact, all signs strict:",
      stats["n"],ntypes,stats["all_exact"],stats["all_positive"])
for j in range(6):
    print(j,"exact optima",stats["exact",j],"strict sign",stats["positive",j],
          "remaining branches",stats["branches",j],"lower bound",low[j],
          "attained",attained[j])
print("unresolved objectives by number of classes:",
      {k:dict(v) for k,v in sorted(pending.items())})
```
