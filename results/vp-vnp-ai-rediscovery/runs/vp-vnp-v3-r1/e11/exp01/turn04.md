```python
from itertools import product, combinations
from collections import defaultdict, Counter
import heapq, time

# Search the integer gradient ideal for monic leading monomials.
# Height >= 8 follows if every 9-variable coordinate set contains one.
def mul(a,b):
    v = (a if b&1 else 0) ^ ((a<<1) if b&2 else 0)
    return v ^ (7 if v&4 else 0)

words = [tuple(4*i+(mul(a,i)^b) for i in range(4))
         for a,b in product(range(4),repeat=2)]
U = [1<<(4*i) for i in range(16)]
guard = 8*sum(U)
def divides(a,b):
    return ((b+guard-a)&guard)==guard
def support(a):
    return sum(1<<i for i in range(16) if (a>>(4*i))&15)
def lcm(a,b):
    return sum(max((a>>(4*i))&15,(b>>(4*i))&15)*U[i] for i in range(16))
def degree(a):
    return sum((a>>(4*i))&15 for i in range(16))

def search(maxdeg):
    G, LM, supp, queue = [], [], [], []
    missing = {sum(1<<i for i in t) for t in combinations(range(16),9)}
    added, skipped = Counter(), Counter()
    def insert(p,d):
        # Min packed exponent in a homogeneous degree is the grevlex leader.
        rem = {}
        while p:
            a = min(p)
            h = next((i for i,b in enumerate(LM) if divides(b,a)),None)
            if h is None:
                rem[a] = p.pop(a)
                continue
            c,shift = p[a],a-LM[h]
            for b,v in G[h].items():
                e = shift+b
                z = p.get(e,0)-c*v
                if z: p[e]=z
                else: p.pop(e,None)
        if not rem: return
        a=min(rem)
        if abs(rem[a])!=1:
            skipped[d]+=1
            return
        if rem[a]<0: rem={e:-c for e,c in rem.items()}
        s=support(a)
        missing.difference_update([t for t in missing if (s&t)==s])
        j=len(G)
        for i,b in enumerate(LM):
            if not (s&supp[i]): continue
            m=lcm(a,b)
            D=degree(m)
            if D<=maxdeg: heapq.heappush(queue,(D,j,i,m))
        G.append(rem); LM.append(a); supp.append(s); added[d]+=1
    for v in range(16):
        insert({sum(U[i] for i in w if i!=v):1 for w in words if v in w},3)
    start=time.monotonic()
    last=3
    while queue and missing and time.monotonic()-start<210:
        d,j,i,m=heapq.heappop(queue)
        if d!=last:
            print("through degree",last,"basis",len(G),"uncovered",len(missing),flush=True)
            last=d
        f={m-LM[j]+b:c for b,c in G[j].items()}
        for b,c in G[i].items():
            e=m-LM[i]+b
            z=f.get(e,0)-c
            if z: f[e]=z
            else: f.pop(e,None)
        insert(f,d)
    print("monic additions",dict(added),"skipped nonunit leaders",dict(skipped))
    print("uncovered 9-sets",len(missing),"pending pairs",len(queue))
    if missing:
        print("sample uncovered:",[i for i in range(16) if (min(missing)>>i)&1])
search(7)
```
