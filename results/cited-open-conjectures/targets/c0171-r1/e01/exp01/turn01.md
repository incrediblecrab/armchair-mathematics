```python
from collections import defaultdict, Counter
from functools import cache
from math import gcd, isqrt
import networkx as nx
import sympy as sp

W, RMAX, S = 6, 32, 1 << 100
widths = range(1, W + 1)
ks = {a: [k for k in range(a) if (a*k) % 2 == 0] for a in widths}

@cache
def edge(m, d, e):
    # Exact floor of S*m/sqrt(d*e).
    return isqrt((S*m)**2 // (d*e))

def certificate(A, K, Q):
    G = nx.Graph()
    for i, (a, k) in enumerate(zip(A, K)):
        for x in range(a):
            G.add_node((i, x))
            for j in range(1, k//2 + 1):
                G.add_edge((i, x), (i, (x+j) % a))
            if k % 2:
                G.add_edge((i, x), (i, (x+a//2) % a))
    for i, q in enumerate(Q):
        g = gcd(A[i], A[i+1])
        for x in range(A[i]):
            for y in range(A[i+1]):
                if (y-x) % g < q:
                    G.add_edge((i, x), (i+1, y))
    assert nx.is_connected(G) and G.number_of_edges() >= len(G)
    rad = nx.radius(G)
    hist = Counter(G.degree[u]*G.degree[v] for u, v in G.edges)
    gap = sp.simplify(sum(m/sp.sqrt(z) for z, m in hist.items()) - rad)
    assert rad == len(A)//2
    return dict(n=len(G), rad=rad, degree_product_counts=dict(sorted(hist.items())),
                exact_gap=str(gap), approx_gap=float(gap))

def search(sparse):
    # A half-chain ends at width a with a reserved outgoing interface (a,b,q).
    # Its cost includes all its internal bag terms but not that interface.
    opts = {
        a: [(b, q, a*b*q//gcd(a, b), q < gcd(a, b))
            for b in widths
            for q in (range(1, gcd(a, b)+1) if sparse else (gcd(a, b),))]
        for a in widths
    }
    H = {}
    for a in ([1] if sparse else widths):
        for b, q, m, thin in opts[a]:
            for k in ks[a]:
                d = k + m//a
                H[a,b,q,d,False,thin] = (S*a*k//(2*d), ((a,k,q),))

    global_best = None
    for r in range(2, RMAX+1):
        N = {}
        for (u,a,oldq,e,wide,thin), (cost,path) in H.items():
            m0 = u*a*oldq//gcd(u,a)
            for b,q,m,thin1 in opts[a]:
                for k in ks[a]:
                    d = k + (m0+m)//a
                    z = cost + edge(m0,e,d) + S*a*k//(2*d)
                    key = (a,b,q,d,wide or a>1,thin or thin1)
                    if key not in N or z < N[key][0]:
                        N[key] = (z, path+((a,k,q),))
        H = N
        by_interface = defaultdict(list)
        for (a,b,q,d,w,h), (cost,path) in H.items():
            by_interface[a,b,q].append((d,w,h,cost,path))
        best = None
        for (a,b,q), left in by_interface.items():
            if a>b or (sparse and a!=1):
                continue
            m = a*b*q//gcd(a,b)
            for d,w,h,cost,P in left:
                for e,v,j,cost1,T in by_interface[b,a,q]:
                    if not (w or v) or (sparse and not (h or j)):
                        continue
                    lower = cost + cost1 + edge(m,d,e) - r*S
                    if best is None or lower < best[0]:
                        best = (lower,P,T)
        if best is None:
            continue
        lower,P,T = best
        A = tuple(x[0] for x in P+T[::-1])
        K = tuple(x[1] for x in P+T[::-1])
        Q = tuple(x[2] for x in P) + tuple(x[2] for x in T[:-1][::-1])
        if r in (2,3,4,8,16,32):
            print("r", r, "certified min gap interval:",
                  f"[{lower}, {lower+4*r-1}) / 2^100",
                  "approx", round(lower/S, 10))
        if global_best is None or lower < global_best[0]:
            global_best = (lower,r,A,K,Q)
        if lower < 0:
            print("negative lower endpoint: checking witness", A,K,Q,
                  certificate(A,K,Q), flush=True)
            if certificate(A,K,Q)["approx_gap"] < 0:
                break
    if global_best:
        lower,r,A,K,Q = global_best
        print("all tested radii: certified lower bound", lower, "/ 2^100")
        print("closest lower-endpoint witness: A =", A, "K =", K, "Q =", Q)
        print(certificate(A,K,Q), flush=True)

for sparse in (False, True):
    print("STRICTLY SPARSE (singleton ends and a singleton middle)" if sparse
          else "COMPLETE (unrestricted ends)", flush=True)
    search(sparse)
```
