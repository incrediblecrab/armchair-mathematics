```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver
from time import monotonic

E=list(combinations(range(12),2))
ix={e:i for i,e in enumerate(E)}
def ap(S):
    a,b,c,d,e,f=S
    return ((a,f),(b,f),(b,e),(c,e),(c,d))
P=[(1<<i, e) for i,e in enumerate(E)]
F=[[-1-ix[e] for e in combinations(S,2)] for S in combinations(range(12),3)]
F += [[1+ix[e] for e in ap(S)] for S in combinations(range(12),6)]
A=[]
with Solver(name='cadical195',bootstrap_with=F) as s:
    while s.solve():
        m=s.get_model()
        R=sum(1<<i for i in range(66) if m[i]>0)
        A.append(R)
        s.add_clause([-v for v in m[:66]])
print("direct 12 templates",Counter(a.bit_count() for a in A),flush=True)

# Find maximal blue attachment masks in each of the 13 insertion gaps.
# This accounts for all paths using exactly one inserted vertex.
def attachments(R):
    out=[]
    for g in range(13):
        bad=set()
        for S in combinations(range(12),5):
            s=sorted((*S,12),key=lambda x: 2*g-1 if x==12 else 2*x)
            star=0
            for u,v in ap(s):
                if u==12 or v==12: star |= 1<<(v if u==12 else u)
                elif R>>ix[u,v]&1: break
            else: bad.add(star)
        allowed=bytearray([1])*4096
        for p in bad:
            t=4095^p
            z=t
            while True:
                allowed[z|p]=0
                if not z: break
                z=(z-1)&t
        out.append([x for x in range(4096) if allowed[x] and
                    all(not allowed[x|b] for b in (1<<j for j in range(12)) if not x&b)])
    return out

t0=monotonic()
H=Counter(); extreme=None
for R in A:
    stars=attachments(R)
    ind=[False]*4096
    ind[0]=True
    adj=[sum(1<<(j if i==a else a) for (a,j),b in ix.items()
             if i in (a,j) and R>>b&1) for i in range(12)]
    for x in range(1,4096):
        bit=x&-x
        ind[x]=ind[x^bit] and not adj[bit.bit_length()-1]&x
    # Outside the red neighborhood of a degree-12 pivot in an n=19
    # avoider lie six vertices. They cannot be a blue K6. Any red pair
    # among the six must have independent common red neighbors in the core.
    pairs=[(i,j) for i in range(13) for j in range(i,13)
           if any(ind[4095^(p|q)] for p in stars[i] for q in stars[j])]
    H[len(pairs)]+=1
    if extreme is None or len(pairs)>extreme[0]:
        extreme=(len(pairs),hex(R),stars,pairs)
print("number of potentially usable gap pairs per template:",sorted(H.items()),flush=True)
print("maximum example",extreme,"seconds",round(monotonic()-t0,2),flush=True)
```
