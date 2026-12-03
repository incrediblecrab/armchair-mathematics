```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import networkx as nx
import numpy as np

def greedy(t):
    n = 2 + sum(d-1 for d in t)
    p = [-1]
    for i,d in enumerate(t):
        p.extend([i]*(d-(i != 0)))
    assert len(p) == n
    return p

def mul(p,x):
    s = x[:]
    for i in range(len(p)-1,0,-1):
        s[p[i]] += s[i]
    y = [sum(s[1:])]
    for i in range(1,len(p)):
        y.append(y[p[i]] + s[0] - 2*s[i])
    return y

def bounds(p,m):
    x = [1]*len(p)
    for _ in range(m):
        x = mul(p,x)
    r = list(map(F,mul(p,x),x))
    return min(r),max(r)

@lru_cache(None)
def parts(s,k,h):
    if not k:
        return ((),) if s == 0 else ()
    return tuple((v,)+rest for v in range(min(h,s-k+1),(s+k-1)//k-1,-1)
                 for rest in parts(s-v,k-1,v))

def complete(n,D):
    q,r = divmod(n-2,D-1)
    return (D,)*q + ((r+1,) if r else ())

def perms(t):
    counts = Counter(t)
    keys = list(counts)
    row = [0]*len(t)
    def visit(i):
        if i == len(row):
            yield tuple(row)
        else:
            for v in keys:
                if counts[v]:
                    counts[v] -= 1
                    row[i] = v
                    yield from visit(i+1)
                    counts[v] += 1
    return np.array(list(visit(0)),dtype=np.int64)

def full_parent(S,a):
    order = list(nx.bfs_tree(S,0))
    ix = {v:i for i,v in enumerate(order)}
    p = [-1]*len(S)
    for u,v in nx.bfs_edges(S,0):
        p[ix[v]] = ix[u]
    for i,b in enumerate(a):
        p.extend([ix[i]]*int(b))
    return p

# The log does not give the 27 orders. Reconstruct the Wiener-open lists
# independently, recording orders rather than assuming a particular grid.
counts = {}
opens = defaultdict(list)
ref = {}
scale = 10**12
for D in (4,5,6):
    for n in range(D+1,D*D+27):
        tC = complete(n,D)
        cl,cu = bounds(greedy(tC),36)
        U = F((cu*scale).__floor__()+1,scale)
        ref[D,n] = cl,U
        total = op = 0
        for k in (len(tC)+1,len(tC)+2):
            for rest in parts(n-2-(D-1),k-1,D-1):
                t = (D,) + tuple(v+1 for v in rest)
                p = greedy(t)
                mean = F(sum(mul(p,[1]*n)),n)
                total += 1
                if mean <= U:
                    assert mean < cl, (n,D,t,mean,cl,U)
                    op += 1
                    opens[k].append((D,n,t))
        counts[D,n] = total,op

print("Nine consecutive orders starting at Delta^2+2:",
      tuple(sum(counts[D,D*D+2+i][j] for D in (4,5,6) for i in range(9))
            for j in (0,1)))
print("Grid diagnostics: offsets are n-(Delta^2+1); entries are (all,open).")
for D in (4,5,6):
    print(D,[(i,counts[D,D*D+1+i]) for i in range(-2,16)])
# Look for consecutive-nine grids compatible with both logged counts.
choices = {}
for D in (4,5,6):
    choices[D] = []
    for s in range(-8,18):
        if D == 6 and not (s <= 7 <= s+8):
            continue
        vals = [counts[D,D*D+1+i] for i in range(s,s+9)]
        choices[D].append((s,sum(x for x,y in vals),sum(y for x,y in vals)))
matches = [(s,t,u) for s,a,b in choices[4] for t,c,d in choices[5]
           for u,e,f in choices[6] if (a+c+e,b+d+f)==(693,299)]
print("Compatible starting offsets for consecutive-nine grids:",matches)

for k in sorted(j for j in opens if j <= 8):
    cores = []
    for S in nx.nonisomorphic_trees(k):
        dist = dict(nx.all_pairs_shortest_path_length(S))
        M = np.array([[dist[i][j] for j in range(k)] for i in range(k)],dtype=np.int64)
        cores.append((S,M,np.array([S.degree(i) for i in range(k)],dtype=np.int64)))
    tally = Counter()
    beyond = Counter()
    for D,n,t in opens[k]:
        cl,U = ref[D,n]
        threshold = (n*U**2).__ceil__()
        P = perms(t)
        st = Counter(lists=1)
        for S,M,deg in cores:
            if max(deg) > D:
                continue
            A = P-deg
            A = A[(A>=0).all(axis=1)]
            if not len(A):
                continue
            z = (A+1)@M + (n-k)
            ss = (z*z + A*(z+n-2)**2).sum(axis=1)
            survivors = np.flatnonzero(ss < threshold)
            st["valid"] += len(A)
            st["norm_excluded"] += len(A)-len(survivors)
            for i in survivors:
                a = A[i]
                p = full_parent(S,a)
                assert len(p)==n and sum(v*v for v in mul(p,[1]*n))==int(ss[i])
                for m in (4,8,16,32,64,128):
                    lo,hi = bounds(p,m)
                    if hi < cl:
                        print("WIN",D,n,sorted(S.edges()),(a+deg).tolist(),
                              "upper(T)",hi,"lower(C)",cl,flush=True)
                        raise SystemExit
                    if lo > U:
                        break
                else:
                    raise ArithmeticError(("unseparated",D,n,t,lo,hi))
                st["CW_excluded"] += 1
        assert st["valid"] and st["valid"]==st["norm_excluded"]+st["CW_excluded"]
        tally.update(st)
        if n>D*D+1:
            beyond.update(st)
    print("exhausted k",k,"all",dict(tally),"outside theorem",dict(beyond),flush=True)
```
