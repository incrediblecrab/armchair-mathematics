```python
import numpy as np
from collections import Counter

def experiment(kind, n):
    E = kind == "E"
    edges = ([(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)] if E else
             [(k,k+1) for k in range(1,n-1)] + [(n-2,n)])
    i,j = (0,7) if E else (1,3)
    adj = [[] for _ in range(n)]
    A = 2*np.eye(n,dtype=np.int32)
    for a,b in edges:
        a -= 1; b -= 1
        adj[a].append(b); adj[b].append(a)
        A[a,b] = A[b,a] = -1

    def simple(v,k):
        d = v[k]
        if not d: return v
        v = list(v)
        v[k] = -d
        for h in adj[k]: v[h] += d
        return tuple(v)

    # Work with x=w0*u, so maxima correspond to minima u and order reverses.
    # Dynkin coordinates of u*(omega_i+omega_j) index distinct right cosets.
    start = tuple(int(k in (i,j)) for k in range(n))
    wi = tuple(int(k == i) for k in range(n))
    weights = [start]; index = {start:0}
    first = [wi]; rho = [(1,)*n]; parent = [(-1,-1)]; length = [0]; S = []
    for h,v in enumerate(weights):
        row = []
        for k in range(n):
            v1 = simple(v,k)
            b = index.get(v1)
            if b is None:
                b = len(weights); index[v1] = b; weights.append(v1)
                first.append(simple(first[h],k)); rho.append(simple(rho[h],k))
                parent.append((h,k)); length.append(length[h]+1)
            row.append(b)
        S.append(row)
    N = len(weights)
    S = np.array(S,np.int32).T.copy()
    L = np.array(length,np.int32)
    P = np.array(rho,np.int32)
    F = np.array(first,np.int32)
    G = np.array(weights,np.int32)-F
    inI = np.any(F!=F[0],axis=1) & np.any(G!=G[0],axis=1)
    # s_i*s_j <= u iff both commuting letters occur in a reduced word.
    # For every t the same test on the target coset decides t*x <= w.

    roots = [tuple(int(k==a) for k in range(n)) for a in range(n)]
    rp = [(-1,k) for k in range(n)]
    seen = set(roots)
    for h,r in enumerate(roots):
        for k in range(n):
            c = 2*r[k]-sum(r[a] for a in adj[k])
            if c >= 0: continue
            v = list(r); v[k] -= c; v = tuple(v)
            if v not in seen:
                seen.add(v); roots.append(v); rp.append((h,k))
    m = len(roots)
    assert m == (120 if E else n*(n-1))
    R = np.empty((m,N),np.int32)
    for a,(h,k) in enumerate(rp):
        R[a] = S[k] if h<0 else S[k,R[h,S[k]]]
    deg = np.sum(inI[R],axis=0)
    q = deg-(m-2)
    assert set(q[inI]).issubset({0,1,2})
    pos = inI & (q>0)
    zero = inI & (q==0)
    eligible = np.zeros(N,np.int32); positive = eligible.copy()
    allpos = eligible.copy()
    covers = np.full((m,N),N,np.int32)
    for a,r in enumerate(roots):
        rr = np.array(r,np.int32)
        v = R[a]; c = P@rr
        up = inI & inI[v] & (c<0)
        allpos += up & pos[v]
        s = np.flatnonzero(up)
        # Compare actual reflected regular weights, not just quotient targets.
        ok = np.all(P[s]-c[s,None]*(A@rr)==P[v[s]],axis=1)
        s = s[ok]
        assert np.all(L[v[s]] < L[s])
        eligible[s] += 1
        positive[s] += pos[v[s]]
        s = s[L[s]==1+L[v[s]]]
        covers[a,s] = v[s]

    # The induced Bruhat order on minimal lifts is graded by Coxeter length.
    # Its covers are exactly the actual reflection products of length gap one.
    def closure(seeds):
        reach = np.r_[seeds,False]
        for l in range(1,int(L.max())+1):
            s = np.flatnonzero(L==l)
            reach[s] |= np.any(reach[covers[:,s]],axis=0)
        return reach[:-1]
    def word(h):
        out = []
        while h:
            h,k = parent[h]; out.append(k+1)
        return tuple(out)
    def esc(h):
        return [roots[a] for a in np.flatnonzero(~inI[R[:,h]])]
    def detail(h):
        surv = []
        for a,r in enumerate(roots):
            b = R[a,h]; rr = np.array(r,np.int32); c = int(P[h]@rr)
            if c<0 and pos[b] and np.array_equal(P[h]-c*(A@rr),P[b]):
                surv.append((r,int(deg[b]),int(L[h]-L[b])))
        return dict(u=word(h), lx=int(m-L[h]), degree=int(deg[h]), escapes=esc(h),
                    eligible=int(eligible[h]), all_positive_up=int(allpos[h]),
                    positive_eligible_root_degree_gap=surv)
    def hist(v):
        return dict(sorted(Counter(map(int,v)).items()))

    decisive = zero & closure(pos)
    print(kind,n,"maxima",N,"l(w)",m-2,"defects",hist(q[inI]),
          "decisive",int(decisive.sum()),"survivors",hist(positive[decisive]),flush=True)
    if E:
        beta = (1,0,1,1,1,1,1,1)
        z = R[roots.index(beta),0]
        seed = np.zeros(N,bool); seed[z] = True
        below = zero & closure(seed)
        print("E seed: u_z",word(z),"l(z)",int(m-L[z]),"d(z)",int(deg[z]),
              "escapes",esc(z),"zero bases below z",int(below.sum()),
              "survivors there",hist(positive[below]),flush=True)
        assert deg[z]==119 and esc(z)==[beta]
    else:
        def dyn(v):
            return tuple(v[k]-v[k+1] for k in range(n-1))+(v[-2]+v[-1],)
        f = [1,0,-1,0]+[0]*(n-4); g = [1,1,-1,-1]+[0]*(n-4)
        h = index[dyn([a+b for a,b in zip(f,g)])]
        assert tuple(F[h])==dyn(f) and tuple(G[h])==dyn(g) and zero[h]
        print("D seed decisive",bool(decisive[h]),detail(h),flush=True)
    if np.any(decisive):
        h = min(np.flatnonzero(decisive),
                key=lambda b:(positive[b],-int(allpos[b]),L[b],b))
        print("strongest base",detail(h),flush=True)
        if not positive[h]:
            reach = np.r_[closure(pos), False]
            path = []
            while not pos[h]:
                a = np.flatnonzero(reach[covers[:,h]])[0]
                h = covers[a,h]; path.append(roots[a])
            print("COUNTEREXAMPLE witness u",word(h),"d",int(deg[h]),
                  "upward cover root path",path,flush=True)

for case in [("E",8),("D",8),("D",10)]:
    experiment(*case)
```
