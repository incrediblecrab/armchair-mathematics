```python
from itertools import combinations, product
from collections import Counter, deque
from types import SimpleNamespace
import numpy as np

def build(n, typ, A):
    N = len(A)
    ix = {a: i for i, a in enumerate(A)}
    def reflection(i, j, sign):
        f = list(range(n + 1))
        f[i], f[j] = sign*j, sign*i
        return tuple(f)
    labels = [(i,j,s) for i,j in combinations(range(1,n+1), 2) for s in (1,-1)]
    if typ == "B":
        labels += [(i,i,-1) for i in range(1,n+1)]
    T = [reflection(*t) for t in labels]
    simples = [(i,i+1,1) for i in range(1,n)]
    simples += [(n,n,-1) if typ == "B" else (n-1,n,-1)]
    S = [labels.index(s) for s in simples]
    def act(f,p):
        return tuple(f[v] if v > 0 else -f[-v] for v in p)
    def triple(p):
        return tuple(sorted(p[:3], key=abs))
    move = np.array([[ix[triple(act(f,a))] for f in T] for a in A], dtype=int)

    # A shortest word taking the base triple to a is its minimal representative.
    # Apply the same word to w0(J) to get the maximal representative.
    base = ix[(1,2,3)]
    p0 = [3,2,1] + [-i for i in range(4,n+1)]
    if typ == "D" and (n-3) % 2:
        p0[-1] *= -1
    P = [None]*N
    P[base] = tuple(p0)
    h = np.full(N,-1)
    h[base] = 0
    queue = deque([base])
    order = []
    lo = np.eye(N,dtype=bool)  # lo[w,x] means x <= w
    while queue:
        x = queue.popleft()
        order.append(x)
        for t in S:
            y = int(move[x,t])
            if h[y] != -1:
                continue
            h[y] = h[x]+1
            P[y] = act(T[t],P[x])
            # Subwords of s * word(x): omit or use the initial s.
            lo[y] = lo[x]
            lo[y,move[lo[x],t]] = True
            queue.append(y)
    assert len(order) == N and len(set(P)) == N
    jlen = 3 + (n-3)*((n-3) if typ == "B" else (n-4))
    L = h+jlen
    def length(p):
        pairs = sum(2*int(a<0) if abs(a)<abs(b) else 1
                    for i,a in enumerate(p) for b in p[i+1:])
        return pairs + (sum(v<0 for v in p) if typ == "B" else 0)
    assert all(triple(p)==A[x] and length(p)==L[x] for x,p in enumerate(P))
    assert typ != "D" or all(sum(v<0 for v in p)%2==0 for p in P)

    # Count every left reflection, including those fixing the triple.
    d = lo[:,move].sum(axis=2,dtype=np.int16)
    q = d-L[:,None]
    assert np.all(q[lo]>=0) and np.all(q.diagonal()==0)
    E = np.zeros((N,N),dtype=bool)
    edge = {}
    for x,p in enumerate(P):
        for t,f in enumerate(T):
            y = int(move[x,t])
            if h[y]>h[x] and act(f,p)==P[y]:
                assert lo[y,x] and (x,y) not in edge
                E[x,y] = True
                edge[x,y] = labels[t]
    # Independent order check: close the actual length-one reflection edges.
    closure = np.eye(N,dtype=bool)
    for y in order:
        for x in np.flatnonzero(E[:,y] & (h==h[y]-1)):
            closure[y] |= closure[x]
    assert np.array_equal(lo,closure)
    return SimpleNamespace(**{k:v for k,v in locals().items()
                              if k in ('A','P','h','lo','L','d','q','E','edge')})

def endpoints(g,w,x):
    return [int(y) for y in np.flatnonzero(g.E[x] & g.lo[w])]

def summary(g):
    stats = Counter(comparable=int(g.lo.sum()), flat=int(((g.q==0)&g.lo).sum()))
    singles = []
    failures = []
    sample = None
    for w in range(len(g.A)):
        pos = g.lo[w] & (g.q[w]>0)
        critical = g.lo[w] & (g.q[w]==0) & g.lo[pos].any(axis=0)
        for x in map(int,np.flatnonzero(critical)):
            stats["critical"] += 1
            det = list(map(int,np.flatnonzero(g.E[x] & pos)))
            if not det:
                z = int(np.flatnonzero(pos & g.lo[:,x])[0])
                failures.append((w,x,z))
                continue
            stats["cover_detected"] += int(any(g.h[y]==g.h[x]+1 for y in det))
            stats["unique_detector"] += int(len(det)==1)
            flips = [y for y in det if g.edge[x,y][0]==g.edge[x,y][1]]
            stats["has_flip_detector"] += int(bool(flips))
            if len(det)==1 and flips:
                singles.append((w,x,det[0]))
            z = min(det,key=lambda y:(g.h[y],y))
            key = (len(det),len(endpoints(g,w,x)),int(g.L[w]),x)
            if sample is None or key<sample[0]:
                sample = (key,(w,x,z))
    stats.update(sole_flip=len(singles), failures=len(failures))
    return dict(stats), singles, failures, sample

def show(g,w,x,z):
    def row(y):
        return (g.A[y],g.P[y],int(g.L[y]),int(g.d[w,y]) if g.lo[w,y] else None)
    print("  (triple, maximal signed permutation, length, degree):")
    print("  x,z,w =",row(x),row(z),row(w))
    print("  x<=z, z<=w, x<=w =",tuple(map(bool,(g.lo[z,x],g.lo[w,z],g.lo[w,x]))))
    print("  all eligible upward (triple, reflection (i,j,sign), length, degree) =",
          [(g.A[y],g.edge[x,y],int(g.L[y]),int(g.d[w,y])) for y in endpoints(g,w,x)])

for n in (6,7,8):
    A = [tuple(i*s for i,s in zip(a,signs))
         for a in combinations(range(1,n+1),3) for signs in product((1,-1),repeat=3)]
    B,D = [build(n,t,A) for t in ("B","D")]
    bs,singles,bfail,bexample = summary(B)
    ds,_,dfail,dexample = summary(D)
    print("\nn =",n,"triples =",len(A))
    print("B",bs)
    print("D",ds)
    for t,g,fail in (("B",B,bfail),("D",D,dfail)):
        if fail:
            print("COUNTEREXAMPLE",t,n)
            show(g,*fail[0])

    outcomes, survivors = Counter(), Counter()
    best = None
    for w,x,z in singles:
        assert not D.E[x,z] and not D.E[z,x]
        xw,xz,zw = map(bool,(D.lo[w,x],D.lo[z,x],D.lo[w,z]))
        qx = int(D.q[w,x]) if xw else None
        qz = int(D.q[w,z]) if zw else None
        outcomes[xw,xz,zw,qx,qz] += 1
        decisive = xw and xz and zw and qx==0 and qz>0
        ys = endpoints(D,w,x) if xw else []
        rep = [y for y in ys if D.q[w,y]>0]
        if decisive:
            survivors[len(rep),sum(D.h[y]==D.h[x]+1 for y in rep)] += 1
        priority = (not decisive,not (xw and xz and zw),qx!=0,
                    not (zw and qz>0),len(rep),len(ys),int(D.L[w]),w,x)
        if best is None or priority<best[0]:
            best = (priority,(w,x,z))
    print("transfers (x<=w,x<=z,z<=w,qx,qz):",dict(outcomes))
    print("flat surviving transfers (#positive replacements,#positive cover replacements):",
          {tuple(map(int,k)):v for k,v in survivors.items()})
    if best:
        print("best transfer, B:")
        show(B,*best[1])
        print("same triples, D:")
        show(D,*best[1])
    elif dexample:
        print("no qualifying B transfer; representative critical D pair:")
        show(D,*dexample[1])
```
