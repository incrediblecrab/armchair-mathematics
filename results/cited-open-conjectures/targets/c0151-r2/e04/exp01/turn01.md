```python
import itertools, math, random
from collections import Counter
import networkx as nx
import numpy as np

rng = random.Random(731009)
stats, examples, seen = {}, {}, set()
simplex3 = np.array([[0,0,0,0],[0,2,-1,-1],[0,-1,2,-1],[0,-1,-1,2]], dtype=np.int64)
scale = 1024
L = scale**2

def record(family, A, w):
    A = np.asarray(A, dtype=np.int64)
    w = np.asarray(w, dtype=np.int64)
    k, n = len(w), int(sum(w))
    E = np.argwhere(np.triu(A, 1))
    W = np.outer(w,w)
    AW = A*W
    t = int(AW.sum())
    if 9*t <= 4*n*n:
        return
    key = (A.tobytes(), w.tobytes())
    if key in seen:
        return
    seen.add(key)
    i,j = E.T
    c = 2*A[i] + A[j]
    assert not np.any(((c == 3).astype(np.int64) @ A) * (c == 3)), "K4"
    r = 3 if np.any(c == 3) else 2
    H = (np.arange(4)[None,:,None] == c[:,None,:]).astype(np.int64)
    d = H @ w
    T = (H @ AW) @ H.transpose(0,2,1)
    dd = d[:,:,None]*d[:,None,:]
    root = np.sqrt(np.maximum(d,1))
    Q = T / (root[:,:,None]*root[:,None,:])
    val,U = np.linalg.eigh(Q)
    neg = np.minimum(val,0)
    best = int(np.argmax((neg*neg).sum(axis=1)))
    F = np.rint(scale*U[best]*np.sqrt(-neg[best])[None,:]/root[best,:,None]).astype(np.int64)
    K = F @ F.T

    def change(h,G,den):
        return sum(2*den*int(a)*int(g)+int(b)*int(g)**2
                   for a,b,g in zip(T[h].flat,dd[h].flat,G.flat))

    need9 = 9*t-4*n*n
    edge = "pass" if need9*L**2+9*change(best,K,L) <= 0 else None
    if edge is None:
        if any(need9*9+9*change(h,simplex3,3) <= 0 for h in range(len(E))):
            edge = "pass"
        else:
            # Rigorous upper bound on ||Q_-||^2 from distance to a rational
            # PSD approximation of Q_+, including the exact tr(Q^2) term.
            Fp = np.rint(scale*U*np.sqrt(np.maximum(val,0))[:,None,:]/root[:,:,None]).astype(np.int64)
            Kp = Fp @ Fp.transpose(0,2,1)
            edge = "fail"
            for h in range(len(E)):
                b = math.lcm(*(int(x) for x in d[h] if x))
                trnum = sum(int(a)**2*(b*b//int(z)) for a,z in zip(T[h].flat,dd[h].flat) if z)
                upper = trnum*L**2+b*b*change(h,-Kp[h],L)
                if 9*upper >= need9*b*b*L**2:
                    edge = "unresolved"
                    break

    # Shared 4-pattern Gram, averaged with actual edge multiplicities.
    ew = w[i]*w[j]
    den = 3*int(ew.sum())
    numer = np.einsum("e,eij->ij", ew, simplex3[c[:,:,None],c[:,None,:]])
    sqnum = sum(int(b)*(den*int(a)+int(z))**2 for b,a,z in zip(W.flat,A.flat,numer.flat))
    margin = 4*n*n*den**2-9*sqnum
    shared = "pass" if margin >= 0 else "fail"
    st = stats.setdefault(family,Counter())
    st[edge,shared] += 1
    st["omega",r] += 1
    if edge != "pass" or shared == "fail":
        key2 = (edge, shared)
        old = examples.get(key2)
        if old is None or margin*old[1] < old[0]*(n*den)**2:
            mask = sum(int(A[a,b]) << h for h,(a,b) in enumerate(itertools.combinations(range(k),2)))
            g = math.gcd(abs(margin),(n*den)**2)
            examples[key2] = (margin,(n*den)**2,(family,k,hex(mask),w.tolist(),n,t,r,
                            (margin//g,(n*den)**2//g)))

def adj(G):
    return nx.to_numpy_array(G,nodelist=list(G),dtype=np.int64)

bases = {
    "anti-C7": adj(nx.complement(nx.cycle_graph(7))),
    "wheel": adj(nx.wheel_graph(6)),
    "Paley17": np.array([[int((i-j)%17 in {1,2,4,8,9,13,15,16}) for j in range(17)] for i in range(17)]),
    "Mycielski-K3": adj(nx.mycielskian(nx.complete_graph(3))),
}
rook = list(itertools.product(range(4),repeat=2))
bases["switched-rook"] = np.array([[int(x!=y and (((x[0]==y[0]) or (x[1]==y[1])) ^
                                  ((x[0]==x[1]) != (y[0]==y[1])))) for y in rook] for x in rook])
for name,A in bases.items():
    k = len(A)
    record(name,A,[1]*k)
    tris = [z for z in itertools.combinations(range(k),3) if all(A[a,b] for a,b in itertools.combinations(z,2))]
    for rep in range(150):
        w = [rng.randint(1,8) for _ in A]
        if rep % 3 and tris:
            for a in rng.choice(tris):
                w[a] += rng.randint(8,50)
        record(name,A,w)

for k in (8,12,16,24):
    pairs = list(itertools.combinations(range(k),2))
    for rep in range(85):
        A = np.zeros((k,k),dtype=np.int64)
        rng.shuffle(pairs)
        if rep % 2:
            neigh = [0]*k
            for a,b in pairs:
                common = neigh[a]&neigh[b]
                if not any((common>>x)&1 and neigh[x]&common for x in range(k)):
                    A[a,b] = A[b,a] = 1
                    neigh[a] |= 1<<b
                    neigh[b] |= 1<<a
            name = "greedy-maximal"
        else:
            parts = [a%3 for a in range(k)]
            p = rng.choice([.70,.80,.88,.94,.98])
            for a,b in pairs:
                if parts[a]!=parts[b] and rng.random()<p:
                    A[a,b] = A[b,a] = 1
            name = "tripartite-deletions"
        record(name,A,[1]*k)
        record(name,A,[rng.randint(1,9) for _ in range(k)])

for k in range(3,18):
    verts = list(itertools.product(range(3),range(k)))
    A = np.array([[int(a!=b and x!=y) for b,y in verts] for a,x in verts])
    record("K3-times-Kk",A,[1]*len(A))
    if k <= 9:
        for rep in range(12):
            record("K3-times-Kk",A,[rng.randint(1,5) for _ in A])

for f,st in stats.items():
    print(f,dict(st))
print("Exact examples by (single-edge test, shared Gram), with most negative shared margin first within each class:")
for key,(_,__,v) in examples.items():
    print(key,v)
print("Example fields: family, types, lex-pair mask, bag sizes, n, 2m, omega, (4n^2-9||A+Y_shared||^2)/n^2.")
```
