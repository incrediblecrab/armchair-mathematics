```python
import itertools
from collections import Counter
import numpy as np

# A parity-matched fibre gives a pair with sum 2*(x,y_x), y_x in F2^2.
# Look for K ~= C2^3 among whole-pair sums of lengths 8,12,16.
# D((C4^6/K) + C4) = 1+4*3+3 = 16, enough for the outsider argument.
# Test EVERY choice of the matched sites and their divided labels.
def orbit_reps(m):
    perms = [[x ^ (1<<i) for x in range(16)] for i in range(4)]
    perms += [[x ^ (((x>>i)&1)<<j) for x in range(16)]
              for i in range(4) for j in range(4) if j!=i]
    tabs = [[sum(1<<p[x] for x in range(8) if a>>x&1) for a in range(256)]
            for p in perms]
    tops = [[sum(1<<p[x+8] for x in range(8) if a>>x&1) for a in range(256)]
            for p in perms]
    rest = {sum(1<<x for x in s) for s in itertools.combinations(range(16),m)}
    while rest:
        a=min(rest); rest.remove(a)
        queue=[a]
        for v in queue:
            for t,u in zip(tabs,tops):
                w=t[v&255] | u[v>>8]
                if w in rest:
                    rest.remove(w); queue.append(w)
        yield [x for x in range(16) if a>>x&1],len(queue)

planes=set()
for a,b,c in itertools.combinations(range(1,64),3):
    if a^b == c: continue
    planes.add(sum(1<<v for v in (0,a,b,c,a^b,a^c,b^c,a^b^c)))
planes=sorted(planes)
assert len(planes)==1395
halfmask=[np.uint64(sum(1<<j for j in range(64) if not j&(1<<i))) for i in range(6)]
def flip(S,i):
    d=np.uint64(1<<i)
    return ((S&halfmask[i])<<d)|((S&~halfmask[i])>>d)
def check(xs):
    span={0}; fixed=[]; free=[]
    for x in xs:
        if (16|x) not in span:
            fixed.append(x)
            span |= {a^(16|x) for a in span}
        else: free.append(x)
    assert len(fixed)==5
    totals=Counter(); ex=None
    for start in range(0,4**len(free),4096):
        codes=np.arange(start,min(start+4096,4**len(free)),dtype=np.uint32)
        D=np.zeros((9,len(codes)),dtype=np.uint64)
        D[0]=1
        for j,x in enumerate(fixed+free):
            n=min(8,j+1)
            S=D[:n].copy()
            for i in range(4):
                if x>>i&1: S=flip(S,i)
            if j>=5:
                y=(codes>>(2*(j-5)))&3
                for i in range(2):
                    S=np.where((y>>i)&1,flip(S,4+i),S)
            D[1:n+1] |= S
        C=D[4]&D[6]&D[8]
        U,idx,ns=np.unique(C,return_index=True,return_counts=True)
        for u,i,num in zip(U,idx,ns):
            u=int(u)
            if not u&1: kind="zero missing"
            elif any(u&g==g for g in planes): kind="plane"
            else: kind="zero present, no plane"
            totals[kind]+=int(num)
            if kind!="plane" and ex is None:
                z=int(codes[i])
                ex=(fixed+free,[0]*5+[(z>>(2*j))&3 for j in range(len(free))],
                    tuple(int(d[i]).bit_count() for d in (D[4],D[6],D[8])),kind)
    return totals,ex

for m in range(9,14):
    total=Counter(); norm=Counter(); ex=None; nr=0
    for xs,w in orbit_reps(m):
        stats,fail=check(xs)
        nr+=1
        for k,v in stats.items():
            norm[k]+=v
            total[k]+=v*w*4**5
        if ex is None and fail is not None: ex=fail
    assert sum(total.values())==len(list(itertools.combinations(range(16),m)))*4**m
    print("matched fibres",m,"AGL support orbits",nr,"normalized tables",dict(norm),
          "labelled",dict(total),"first failure (x, y, layer sizes, reason)",ex,flush=True)
    if len(total)==1 and "plane" in total: break
```
