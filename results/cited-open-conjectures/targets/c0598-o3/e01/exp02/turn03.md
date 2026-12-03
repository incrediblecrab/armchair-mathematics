```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

# For a missing clique j, choose m of the other three cops. For each
# colour concatenate their prescribed subsets cyclically around [n].
# The least total intersection with a label in j is then exactly the
# sum of the two least-load sums, since its colour choices are independent.
def least_load(n, total, take):
    q,r = divmod(total,n)
    return q*take + max(0, take-(n-r))

def domination(h,d,a,n):
    for j in range(4):
        others = [i for i in range(4) if i!=j]
        for m in (1,2,3):
            for I in combinations(others,m):
                v = sum(a[i] for i in I)
                lower = least_load(n,v,a[j])+least_load(n,m*d-v,d-a[j])
                if lower > m*(h-1):
                    return j,I,lower
    return None

pairs = list(combinations(range(6),2))
P = (0,0,1,1,2,2)
cells = [(c,b) for c in range(2) for b in range(1,64)]
rows = [[int(c==t) for c,b in cells] for t in range(2)]
rows += [[int(c==t and (b>>i)&1) for c,b in cells]
         for t in range(2) for i in range(6)]
rows += [[int((b>>i)&(b>>j)&1) for c,b in cells] for i,j in pairs]
A = csc_matrix(np.array(rows,dtype=float))
obj = np.zeros(126)
integral = np.ones(126)
box = Bounds(np.zeros(126),np.full(126,np.inf))
witnesses = {}
tested = set()

def check(h,d,seq,n,w):
    red = [0]*6
    blue = [0]*6
    for t,out in enumerate((red,blue)):
        pos = 0
        for c,b,m in w:
            if c != t: continue
            mask = ((1<<m)-1)<<pos
            pos += m
            for i in range(6):
                if (b>>i)&1: out[i] |= mask
        assert pos<=n
    assert all(red[i].bit_count()==seq[P[i]] and
               blue[i].bit_count()==d-seq[P[i]] for i in range(6))
    edges = []
    for i,j in pairs:
        k = (red[i]&red[j]).bit_count()+(blue[i]&blue[j]).bit_count()
        assert P[i]!=P[j] or k<d
        if P[i]==P[j] or k>=h: edges.append((i,j))
    assert edges==[(i,i+1) for i in range(5)]

def keyseq(d,seq):
    z = tuple(d-x for x in seq)
    return min(seq,seq[::-1],z,z[::-1])

def path(h,d,seq,n):
    seq = keyseq(d,seq)
    key = (h,d,seq)
    if key in witnesses and witnesses[key][0]<=n:
        return key
    if (key,n) in tested: return None
    tested.add((key,n))
    quota = [seq[i] for i in P]
    marg = quota+[d-x for x in quota]
    lo = [0,0]+marg
    hi = [n,n]+marg
    for i,j in pairs:
        if P[i]==P[j]:
            lo.append(0); hi.append(d-1)
        elif j==i+1:
            lo.append(h); hi.append(d)
        else:
            lo.append(0); hi.append(h-1)
    ret = milp(obj,integrality=integral,bounds=box,
               constraints=LinearConstraint(A,lo,hi),
               options={'time_limit':1.2,'mip_rel_gap':0.0})
    if ret.x is None: return None   # Never infer nonexistence from the solver.
    v = [int(round(x)) for x in ret.x]
    assert min(v)>=0
    w = [(t,b,m) for (t,b),m in zip(cells,v) if m]
    support = max(sum(m for c,b,m in w if c==t) for t in (0,1))
    check(h,d,seq,n,w)
    witnesses[key] = support,w
    return key

def solve(h,d,a):
    n0 = max(a[-1],d-a[0])
    c = n0
    while c<=6*d and domination(h,d,a,c): c+=1
    if c>6*d: return n0,c,None
    seqs = sorted({keyseq(d,p) for p in permutations(a,3)},
                  key=lambda p:(max(p)-min(p), abs(2*p[1]-p[0]-p[2]), p))
    for n in range(c,6*d+1):
        for p in seqs:
            key = h,d,p
            if key in witnesses and witnesses[key][0]<=n:
                return n0,c,(n,key)
        for p in seqs:
            key = path(h,d,p,n)
            if key is not None: return n0,c,(n,key)
    return n0,c,None

schedule = [(3,9),(4,11),(5,13),(6,15),(8,19),(10,23),
            (3,10),(4,12),(5,14),(6,16),
            (3,11),(4,13),(5,15),(3,12),(4,14),(3,13),(3,14),(3,15)]
start = time.monotonic()
for h,d in schedule:
    hist=Counter()
    windows=[]
    examples=[]
    for a in combinations(range(h,d-h+1),4):
        if time.monotonic()-start>215: break
        n0,c,ans = solve(h,d,a)
        if ans:
            n,key = ans
            hist[n-c]+=1
            if n>c: windows.append((a,c,n-1))
            if not examples:
                examples.append((a,n0,c,n,domination(h,d,a,c-1) if c>n0 else None,
                                 key[2],witnesses[key][0]))
        elif c<=6*d:
            windows.append((a,c,6*d))
            hist["no witness"]+=1
        else: hist["all dominated"]+=1
    print("h,d",h,d,"quota tuples",sum(hist.values()),
          "gap lengths",dict(hist),"example (a,n0,first undominated,witness n,"
          "last domination certificate,canonical path quotas,support)",examples,
          "unresolved intervals",windows[:12],flush=True)
    if time.monotonic()-start>215: break
print("distinct verified six-set two-colour certificates",len(witnesses))
for key in [(3,9,(3,4,5)),next(iter(witnesses),None)]:
    if key in witnesses:
        print("explicit certificate",key,"(n, [colour,membership mask,count])",witnesses[key])
        break
```
