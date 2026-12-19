```python
import os
for lib in ("OPENBLAS", "MKL", "OMP"):
    os.environ[lib + "_NUM_THREADS"] = "1"

import numpy as np
from functools import lru_cache

D = 1 << 46
Q = 1 << 20

# Intern rooted trees by their unordered multiset of child IDs.
ids, children, size, height = {}, [], [], []
def node(f):
    f = tuple(sorted(f))
    if f not in ids:
        ids[f] = len(children)
        children.append(f)
        size.append(1 + sum(size[t] for t in f))
        height.append(1 + max((height[t] for t in f), default=-1))
    return ids[f]

leaf = node(())
forests = [[()]]
for s in range(1, 6):
    fs = [f + (t,) for t in range(len(children)) if size[t] <= s
          for f in forests[s-size[t]] if not f or f[-1] <= t]
    forests.append(fs)
    for f in fs:
        node(f)

# Height h, a path of h edges to a leaf, two additional leaf siblings
# of that leaf, and b further vertices. The height bound preserves diameter.
@lru_cache(None)
def end(h, b):
    if h == 1:
        return (node((leaf,) * (3+b)),)
    return tuple(sorted({node((t,) + f)
                         for j in range(b+1) for t in end(h-1, j)
                         for f in forests[b-j]
                         if all(height[u] < h for u in f)}))

def census(n):
    d = n-10
    h = (d-1)//2
    roots = []
    for spare in (range(6) if d % 2 == 0 else (0,)):
        for b in range((5-spare)//2 + 1):
            c = 5-spare-b
            for x in end(h, b):
                for y in end(h, c):
                    if b == c and x > y:
                        continue
                    if d % 2:
                        roots.append(node(children[x] + (y,)))
                    else:
                        for f in forests[spare]:
                            roots.append(node((x,y) + f))
    assert len(roots) == len(set(roots))
    assert all(size[t] == n for t in roots)
    return roots

def parents(t):
    types, par = [t], [-1]
    for i, u in enumerate(types):
        types.extend(children[u])
        par.extend([i]*len(children[u]))
    return tuple(par)

# Number above p/q: negative inertia of pI-qA. A[i] and B[i] are
# the scaled subtree determinant and root-deletion determinant.
def above(par, p, q):
    assert q > 1 and q & (q-1) == 0 and p % 2
    a, b = [p]*len(par), [1]*len(par)
    neg, qq = 0, q*q
    for i in range(len(par)-1, 0, -1):
        u, v, j = a[i], b[i], par[i]
        neg += (u < 0) != (v < 0)
        a[j], b[j] = a[j]*u - qq*b[j]*v, b[j]*u
    return neg + ((a[0] < 0) != (b[0] < 0))

def eigen_guides(pars):
    m, n = len(pars), len(pars[0])
    A = np.zeros((m,n,n))
    ix = np.arange(m)[:,None]
    p = np.asarray(pars)[:,1:]
    j = np.arange(1,n)
    A[ix,p,j] = A[ix,j,p] = 1
    return np.linalg.eigvalsh(A)[:, -2:][:, ::-1]

def odd_floor(x):
    return 2*int((x-1)//2)+1

def certify(par, w):
    lo = []
    for j, x in enumerate(w, 1):
        a = odd_floor(x*D)
        while above(par, a, D) < j:
            a -= 2
        while above(par, a+2, D) >= j:
            a += 2
        lo.append(a)
    a,b = lo
    cnt = tuple(above(par, p, D) for p in (a,a+2,b,b+2))
    assert cnt == (1,0,2,1)
    return (a-b-2, a-b+2), (a,b), cnt

def attachments(par):
    n = len(par)
    adj = [[] for _ in par]
    for i in range(1, n):
        j = par[i]
        adj[i].append(j)
        adj[j].append(i)
    def far(x):
        order, prev = [x], {x:None}
        for u in order:
            for v in adj[u]:
                if v not in prev:
                    prev[v] = u
                    order.append(v)
        return order[-1], prev
    y, prev = far(far(0)[0])
    path = []
    while y is not None:
        path.append(y)
        y = prev[y]
    label = {u:i for i,u in enumerate(path)}
    queue, extra = path.copy(), []
    for u in queue:
        for v in adj[u]:
            if v not in label:
                label[v] = len(label)
                extra.append((label[u],label[v]))
                queue.append(v)
    return len(path)-1, extra

def comet(n,k):
    ell = n-2*k
    return tuple([-1]+list(range(ell-1))+[0]*k+[ell-1]*k)

for n in (27,28):
    comets = []
    for k in range((n-2)//2+1):
        p = comet(n,k)
        ci, ab, cnt = certify(p, eigen_guides([p])[0])
        comets.append((ci,k,ab,cnt))
    comets.sort()
    cg, ck, cab, ccnt = comets[0]
    assert cg[1] < min(row[0][0] for row in comets[1:])
    print("ORDER", n, "D", D, "comet winner (gap bounds,k,root floors,counts)",
          comets[0], flush=True)
    print("All comet D*g lower bounds in k order (upper = lower+4):",
          [row[0][0] for row in sorted(comets,key=lambda z:z[1])], flush=True)

    roots = census(n)
    data = []
    for i in range(0,len(roots),256):
        ps = [parents(t) for t in roots[i:i+256]]
        data.extend(zip(ps,eigen_guides(ps)))
    best = min(range(len(data)),key=lambda i:data[i][1][0]-data[i][1][1])
    bp,bw = data[best]
    bg,bab,bcnt = certify(bp,bw)
    print("Seeded unmarked classes", len(roots), "best candidate",
          attachments(bp), "D*g", bg, "root floors", bab, "counts", bcnt, flush=True)

    # Every dismissal needs an EXACT interval of width >= the incumbent
    # upper bound strictly between lambda_2 and lambda_1.
    width = 2*((bg[1]*Q + 2*D-1)//(2*D))
    screened = fine = 0
    unresolved = []
    for i,(par,w) in enumerate(data):
        if i == best:
            continue
        p = odd_floor(((w[0]+w[1])*Q-width)/2)
        if above(par,p,Q) == above(par,p+width,Q) == 1:
            screened += 1
        else:
            gi, ab, cnt = certify(par,w)
            fine += 1
            if gi[0] <= bg[1]:
                unresolved.append((attachments(par),gi,ab,cnt))
    print("Other classes excluded at Q, fine checks, unresolved:",
          screened, fine, unresolved, "Q,width:", Q, width)
    print("Ratio strict interval (numerator,denominator):",
          (bg[0],cg[1]), (bg[1],cg[0]), flush=True)
```
