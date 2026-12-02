```python
from collections import Counter
from itertools import product, combinations_with_replacement
from math import comb, lcm
import os, pickle

work = "/tmp/corank3_n15_qwx4_1n2"
with open(os.path.join(work,"weights.pkl"),"rb") as f:
    D,W = pickle.load(f)

def parts(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for rest in parts(n-i,i):
            yield (i,)+rest

def signed(g):
    return (g[0],) + tuple((-1)**s*sum((-1)**j*q**(5-j)*x for j,x in enumerate(g))
                            for s,q in enumerate((400,30,6,1),1)) + (g[5],)

def divD(g):
    assert all(v%D==0 for v in g)
    return tuple(v//D for v in g)

def model(s):
    k = len(s)
    a = tuple(sorted(set(s)))
    h = tuple(s.count(x) for x in a)
    pairs = tuple((i,j) for i,j in combinations_with_replacement(range(len(a)),2)
                  if i!=j or h[i]>=2)
    def paircounts(t):
        return tuple(t[i]*t[j] if i!=j else comb(t[i],2) for i,j in pairs)
    cap = paircounts(h)
    pw = [[W[a[i],a[i]+a[j]][v]+W[a[j],a[i]+a[j]][v] for v in range(6)]
          for i,j in pairs]
    def pairgamma(p):
        return tuple(sum(c*w[v] for c,w in zip(p,pw)) for v in range(6))
    base = divD(pairgamma(cap))
    lines = []
    for t in product(*(range(hi+1) for hi in h)):
        size = sum(t)
        if not 3<=size<k:
            continue
        b = sum(x*y for x,y in zip(a,t))
        p = paircounts(t)
        pg = pairgamma(p)
        loss = divD(tuple(pg[v]-sum(c*W[x,b][v] for x,c in zip(a,t) if c)
                          for v in range(6)))
        lines.append((t,size,p,loss,signed(loss)))
    lines.sort(key=lambda l:-l[1])
    return a,h,pairs,cap,base,lines

L = lcm(*(comb(t,2) for t in range(3,15)))
def longest_bounds(M):
    a,h,pairs,cap,base,lines = M
    best = [max([0]+[l[4][j] for l in lines]) for j in range(6)]
    upper = best.copy()
    unresolved = [0]*6
    for t,sz,p,g,val in lines:
        rem = tuple(c-u for c,u in zip(cap,p))
        density = [[0]*6 for _ in pairs]
        for u,uz,up,ug,uv in lines:
            if uz>sz or uz>sum(h)-sz+1:
                continue
            if sum(max(0,c+d-e) for c,d,e in zip(t,u,h))>1:
                continue
            if any(d>c for d,c in zip(up,rem)):
                continue
            unit = L//comb(uz,2)
            v = [x*unit for x in uv]
            for i,c in enumerate(up):
                if c:
                    density[i] = list(map(max,density[i],v))
        for j in range(6):
            ub = val[j]+sum(c*d[j] for c,d in zip(rem,density))//L
            upper[j] = max(upper[j],ub)
            unresolved[j] += (ub>best[j])
    return best,upper,unresolved

models = {}
stats = Counter()
signmin = [None]*6
worst = [None]*6
for s in parts(15):
    if len(s)<3:
        continue
    M = models[s] = model(s)
    b,u,z = longest_bounds(M)
    ev = signed(M[4])
    for j in range(6):
        stats["exact",j] += (u[j]==b[j])
        stats["positive",j] += (u[j]<ev[j])
        stats["unresolved_long_lines",j] += z[j]
        item = (ev[j]-u[j],s)
        if signmin[j] is None or item<signmin[j]:
            signmin[j] = item
        item = (u[j]-b[j],s)
        if worst[j] is None or item>worst[j]:
            worst[j] = item
    stats["all_exact"] += (u==b)
    stats["all_positive"] += all(x<y for x,y in zip(u,ev))
with open(os.path.join(work,"models.pkl"),"wb") as f:
    pickle.dump(models,f)
print("Partitions, one-line types:",len(models),sum(len(M[-1]) for M in models.values()))
print("All six one-line optima certified:",stats["all_exact"])
print("All six signs certified:",stats["all_positive"])
for j in range(6):
    print(j,"exact optima",stats["exact",j],"strict sign",stats["positive",j],
          "remaining branches",stats["unresolved_long_lines",j],
          "lowest certified margin",signmin[j],"largest optimization gap",worst[j])
```
