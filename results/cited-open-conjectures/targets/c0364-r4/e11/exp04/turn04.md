```python
from collections import defaultdict, deque
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Independently count the FULL target fibers for the two reported pairs.
# Use integer edge gradients; no previously generated files or split-hive lists.
@lru_cache(None)
def mesh(n):
    P = [(i,j) for i in range(n+1) for j in range(i,n+1)]
    pi = {p:k for k,p in enumerate(P)}
    E = {}
    incident = defaultdict(list)
    rules = []
    def grad(a,b):  # signed 1-based index for h(b)-h(a)
        if a>b:
            return -grad(b,a)
        if (a,b) not in E:
            E[a,b] = len(E)+1
        return E[a,b]
    for i,j in P:
        p,d = (i,j),(i+1,j+1)
        for q in ((i+1,j),(i,j+1)):
            if q not in pi or d not in pi:
                continue
            t = (grad(p,d),-grad(p,q),-grad(q,d))
            rules.extend((t,tuple(-v for v in t)))
            for a,b,c in ((p,d,q),(p,q,d),(q,d,p)):
                incident[tuple(sorted((a,b)))].append(c)
    rh = []
    for (u,v),ends in incident.items():
        if len(ends)!=2:
            continue
        a,b = ends
        rh.append([pi[p] for p in (u,v,a,b)])
        rules.extend(((grad(a,u),grad(b,v)),(grad(a,v),grad(b,u))))
    dep = [[] for _ in range(len(E))]
    for j,r in enumerate(rules):
        for v in r:
            dep[abs(v)-1].append(j)
    return P,E,rules,dep,np.array(rh)

def exact_fiber(triple):
    n = max(map(len,triple))
    l,u,v = (tuple(p)+(0,)*(n-len(p)) for p in triple)
    P,E,rules,dep,rh = mesh(n)
    lo,hi = [0]*len(E),[sum(v)]*len(E)
    for i in range(n):
        for e,w in ((((0,i),(0,i+1)),l[i]),(((i,n),(i+1,n)),u[i]),
                    (((i,i),(i+1,i+1)),v[i])):
            k = E[e]-1
            lo[k] = hi[k] = w
    sol = []
    def dfs(lo,hi,todo):
        Q = deque(todo)
        while Q:
            r = rules[Q.popleft()]
            upper = sum(hi[z-1] if z>0 else -lo[-z-1] for z in r)
            if upper<0:
                return
            for z in r:
                k = abs(z)-1
                if z>0 and hi[k]-upper>lo[k]:
                    lo[k] = hi[k]-upper
                    Q.extend(dep[k])
                if z<0 and lo[k]+upper<hi[k]:
                    hi[k] = lo[k]+upper
                    Q.extend(dep[k])
        k = min((i for i in range(len(E)) if hi[i]>lo[i]),
                key=lambda i:(hi[i]-lo[i],-len(dep[i])),default=-1)
        if k<0:
            h = {}
            for i,j in P:
                if i==j:
                    h[i,j] = sum(v[:i])
                else:
                    h[i,j] = h[i,j-1]+lo[E[(i,j-1),(i,j)]-1]
            H = np.array([h[p] for p in P],np.int64)
            a,b,c,d = rh.T
            assert np.all(H[a]+H[b]>=H[c]+H[d])
            assert all(h[q]-h[p]==lo[k-1] for (p,q),k in E.items())
            sol.append(H)
            return
        for w in range(lo[k],hi[k]+1):
            L,U = lo.copy(),hi.copy()
            L[k] = U[k] = w
            dfs(L,U,dep[k])
    dfs(lo,hi,range(len(rules)))
    return np.array(sol)

def rank_mod(A,p=1009):
    A = A.copy()%p
    k = 0
    for j in range(A.shape[1]):
        hits = np.flatnonzero(A[k:,j])
        if not len(hits):
            continue
        s = k+int(hits[0])
        A[[k,s]] = A[[s,k]]
        c = A[k]*pow(int(A[k,j]),-1,p)%p
        A[k+1:] = (A[k+1:]-A[k+1:,j:j+1]*c)%p
        k += 1
    return k

def dimension_cert(n,H):
    P,E,rules,dep,rh = mesh(n)
    mask = [i for i,(a,b) in enumerate(P) if 0<a<b<n]
    R = np.zeros((len(rh),len(P)),np.int64)
    for r,(a,b,c,d) in zip(R,rh):
        r[[a,b]] = 1
        r[[c,d]] = -1
    tight = R[np.all(R@H.T==0,axis=1)][:,mask]
    tight = tight[np.any(tight!=0,axis=1)]
    # Only use a numerical solver to propose a certificate. Verify all signs
    # and every column of the positive dependence over the rationals.
    res = linprog(np.ones(len(tight)),A_eq=tight.T,b_eq=np.zeros(len(mask)),
                  bounds=(1,None),method="highs")
    lower = rank_mod((H-H[0])[:,mask])
    if not res.success:
        return (lower,None)
    w = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
    assert min(w)>0
    assert all(sum(a*int(b) for a,b in zip(w,col) if b)==0 for col in tight.T)
    return (lower,len(mask)-rank_mod(tight),len(tight),max(t.denominator for t in w))

pairs = [
    (((4,4,4,3,3,2,0,0),(4,4,3,3,0,0,0,0),(6,6,5,4,4,3,3,3)),
     ((4,4,4,3,3,1,0,0),(4,4,3,3,0,0,0,0),(6,5,5,4,4,3,3,3))),
    (((4,4,4,4,1,1,0,0),(4,4,4,3,2,0,0,0),(6,6,5,4,4,4,3,3)),
     ((4,4,4,4,2,1,0,0),(4,4,4,3,3,0,0,0),(7,7,5,4,4,4,3,3)))
]
def conjugate(p):
    return tuple(sum(a>=j for a in p) for j in range(1,max(p)+1))
for k,(x,y) in enumerate(pairs,1):
    z = tuple(tuple(a+b for a,b in zip(p,q)) for p,q in zip(x,y))
    B = tuple(map(conjugate,z))
    for label,boundary in (("x+y",z),("B",B)):
        n = max(map(len,boundary))
        print("pair",k,label,"rank",n,flush=True)
        for m in ((1,) if label=="x+y" else (1,2,3)):
            H = exact_fiber(tuple(tuple(m*a for a in p) for p in boundary))
            print("m",m,"full LR count",len(H),
                  "real dimension (certified lower, upper; tight rows, max denominator):",
                  dimension_cert(n,H),flush=True)
```
