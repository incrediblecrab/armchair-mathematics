```python
from itertools import combinations_with_replacement, product
from collections import Counter
from math import comb, gcd
from functools import reduce
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Enlarge the contexts to faces. We only keep two exact consequences of
# support on allowable face colorings; neither requires a symmetric table.
#
# (1) On every 10-face the alternating sum of colors vanishes. Otherwise
# one parity agreement class H occupies > half the face. The signed cube
# adjacency A, recursively [[A,I],[I,-A]] starting at [0], squares to 10 I
# and has trace zero. Its +sqrt(10) eigenspace therefore intersects the
# coordinate subspace supported on H nontrivially. But A[H,H] has absolute
# row sums <= 3: every internal edge of H changes color. Contradiction.
# This gives multilinear degree <= 9 (also for restrictions).
#
# (2) Across a marked coordinate, the signed difference of colors has
# degree <= 8 on the other coordinates. Squaring gives the disagreement
# indicator, of degree <= 16 after multilinearization. Thus on every
# parallel family of marked edges indexed by a 17-face the alternating
# sum of disagreements vanishes. This constraint uses the two-color
# distribution of an edge, not just its individual vertex marginals.
#
# Test these identities jointly with the conditional star budgets.
def face_test(profile, R, edge_faces=True):
    sizes = tuple(s for s,k in enumerate(profile,1) for _ in range(k))
    unit = {(s,w):1 << (4*(4*s+w)) for s in (1,2,3) for w in range(s+1)}
    tag = 1 << 68
    groups = [combinations_with_replacement(range(s+1),k)
              for s,k in enumerate(profile,1)]
    V = [a+b+c for a,b,c in product(*groups) if sum(a)+sum(b)+sum(c)<=R]
    keys = [sum(unit[s,w] for s,w in zip(sizes,v)) for v in V]
    idx = {key:i for i,key in enumerate(keys)}
    N = [[] for _ in V]
    edges = []
    for i,(v,key) in enumerate(zip(V,keys)):
        if sum(v)==R: continue
        seen = set()
        for h,(s,w) in enumerate(zip(sizes,v)):
            if w==s or (s,w) in seen: continue
            seen.add((s,w))
            j = idx[key-unit[s,w]+unit[s,w+1]]
            e = len(V)+len(edges)
            idx[key+tag*(4*s+w)] = e
            edges.append((i,j,h,e))
            rows = list(zip(sizes,v))
            N[i].append((j,e,rows.count((s,w))*(s-w)))
            N[j].append((i,e,(1+rows.count((s,w+1)))*(w+1)))

    nv = len(V)+len(edges)
    lo = [0]*nv
    hi = [1]*nv
    for i,v in enumerate(V):
        if sum(w>0 for w in v)<=1:
            lo[i]=hi[i]=int(any(w==s for s,w in zip(sizes,v)))

    rr,cc,vv,b,names = [],[],[],[],[]
    def add(name,terms,rhs,relax=False):
        j = len(b)
        for k,a in terms:
            if a:
                rr.append(j); cc.append(k); vv.append(a)
        if relax:
            rr.append(j); cc.append(nv); vv.append(-1)
        b.append(rhs); names.append(name)

    for i,j,h,e in edges:
        add("edge",[(i,1),(j,-1),(e,-1)],0)
        add("edge",[(j,1),(i,-1),(e,-1)],0)
        add("edge",[(e,1),(i,-1),(j,-1)],0)
        add("edge",[(e,1),(i,1),(j,1)],2)
    for i,D in enumerate(N):
        d = sum(m for j,e,m in D)
        q = [(e,m) for j,e,m in D]
        add("star1",q+[(i,d-6)]+[(j,-m) for j,e,m in D],0,True)
        add("star0",q+[(i,6-d)]+[(j,m) for j,e,m in D],6,True)

    # One face ending at each high-weight orbit suffices by triangularity:
    # in the alternating difference only its top vertex has full weight.
    # For marked edges the lower endpoint excludes the marked coordinate.
    def difference(i,mark,k):
        v,key = V[i],keys[i]
        if mark>=0: key += tag*(4*sizes[mark]+v[mark])
        terms = {key:1}
        for h in sorted(range(len(v)),key=lambda a:-v[a]):
            if not k: break
            s,w = sizes[h],v[h]
            m = min(w,k)
            if not m: continue
            shifts = [(unit[s,w-r]-unit[s,w]-(tag*r if h==mark else 0),
                       (-1)**r*comb(m,r)) for r in range(m+1)]
            nxt = Counter()
            for a,x in terms.items():
                for shift,y in shifts: nxt[a+shift] += x*y
            terms = nxt
            k -= m
        assert k==0
        row = [(idx[key],x) for key,x in terms.items() if x]
        kind = "17-face edges" if mark>=0 else "10-face colors"
        add(kind,row,0,True)
        add(kind,[(j,-x) for j,x in row],0,True)

    for i,v in enumerate(V):
        if sum(v)>=10: difference(i,-1,10)
    if edge_faces:
        for i,j,h,e in edges:
            if sum(V[i])>=17: difference(i,h,17)

    A = coo_matrix((vv,(rr,cc)),shape=(len(b),nv+1),dtype=np.int64).tocsr()
    b = np.array(b,dtype=np.int64)
    obj = np.zeros(nv+1); obj[-1]=1
    res = linprog(obj,A_ub=A,b_ub=b,
                  bounds=list(zip(lo,hi))+[(0,None)],method="highs",
                  options={"time_limit":16})
    prefix = (profile,R,A.shape)
    if not res.success:
        print(prefix,res.message,flush=True)
        return "?"
    if res.fun<=1e-9:
        print(prefix,"not excluded (numerical)",flush=True)
        return "~"
    # Check an integer dual at slack ZERO; the independent semantic box
    # bounds pay for arbitrary rounding residual, so no tolerance is used.
    raw = np.maximum(0,-res.ineqlin.marginals)
    for scale in (10,10**3,10**6,10**9,10**12,10**15):
        y = [int(round(float(t)*scale)) for t in raw]
        g = reduce(gcd,y,0)
        if g>1: y = [t//g for t in y]
        col = [0]*nv
        rhs,kinds = 0,Counter()
        for j,t in enumerate(y):
            if not t: continue
            rhs += t*int(b[j]); kinds[names[j]] += 1
            for z in range(A.indptr[j],A.indptr[j+1]):
                k = A.indices[z]
                if k<nv: col[k] += t*int(A.data[z])
        lower = sum(t*(lo[k] if t>=0 else hi[k]) for k,t in enumerate(col))
        if lower>rhs:
            print(prefix,"EXACT exclusion",lower,">",rhs,dict(kinds),flush=True)
            return "no"
    print(prefix,"uncertified slack",res.fun,flush=True)
    return "?"

start = monotonic()
for p in [(0,0,10),(1,0,9),(2,0,8),(0,5,5),(0,1,9),(1,2,7)]:
    n = sum(s*k for s,k in enumerate(p,1))
    low = 9
    for R in sorted(set([12,16,20,n])):
        if monotonic()-start>235: break
        status = face_test(p,R)
        if status=="no":
            high=R
            while high-low>1 and monotonic()-start<235:
                mid=(high+low)//2
                t=face_test(p,mid)
                if t=="no": high=mid
                elif t=="~": low=mid
                else: break
            break
        if status=="?": break
        low=R
```
