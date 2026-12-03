```python
from fractions import Fraction as F
import networkx as nx
import numpy as np

heights = (0, 1, 2, 4, 8)  # 0 checks the ordering before expansion

def seed(H):
    k = len(H)
    S = H.copy()
    j = k
    for v in range(k):
        for _ in range(3 - H.degree(v)):
            S.add_edge(v, j)
            j += 1
    assert j == 2*k + 2
    return S

def complete_seed(k):
    return nx.Graph((max(0, (v-2)//2), v) for v in range(1, 2*k+2))

def distances(S):
    d = dict(nx.all_pairs_shortest_path_length(S))
    return np.array([[d[i][j] for j in range(len(S))] for i in range(len(S))],
                    dtype=np.int64)

def quotient(D, k, h):
    cells = [(i, 0) for i in range(k)]
    cells += [(i, a) for i in range(k, len(D)) for a in range(h+1)]
    v, a = np.array(cells).T
    b = a[None, :]
    size = 1 << a
    Q = (D[v[:, None], v] + a[:, None] + b) * size
    # In the same binary subtree, subtract twice the sum of LCA depths.
    m = np.minimum(a[:, None], b)
    Q -= (v[:, None] == v) * 2 * (size - (1 << (b-m)))
    assert size.sum() == k + (k+2)*((1 << (h+1))-1)
    assert Q.min() >= 0 and np.array_equal(size[:, None]*Q, (size[:, None]*Q).T)
    return Q.astype(object)

def direct_check(S, k, h, Q):
    G = S.copy()
    groups = [[v] for v in range(k)]
    for v in range(k, len(S)):
        level = [v]
        groups.append(level)
        for _ in range(h):
            nxt = []
            for u in level:
                p = len(G)
                G.add_edges_from(((u, p), (u, p+1)))
                nxt.extend((p, p+1))
            groups.append(nxt)
            level = nxt
    for i, group in enumerate(groups):
        for u in group:
            d = nx.single_source_shortest_path_length(G, u)
            assert all(Q[i,j] == sum(d[w] for w in g) for j,g in enumerate(groups))

def bounds(Q):
    x = np.ones(len(Q), dtype=object)
    for p in range(97):
        y = Q @ x
        if p >= 16 and p % 4 == 0:
            ratios = [F(a,b) for a,b in zip(y,x)]
            lo, hi = min(ratios), max(ratios)
            if hi-lo < F(1, 10**7):
                return lo, hi, p, x
        x = y
    raise ArithmeticError("Perron interval did not converge")

def ceil(x):
    return -((-x.numerator)//x.denominator)

def interval(lo, hi, scale):
    return (int((lo*scale)//1), ceil(hi*scale))

def edges(G):
    return sorted(tuple(sorted(e)) for e in G.edges())

def compact_certificate(Q, x):
    M = max(x)
    z = np.array([max(1, (a*10**10 + M//2)//M) for a in x], dtype=object)
    ratios = [F(a,b) for a,b in zip(Q @ z,z)]
    return z.tolist(), min(ratios), max(ratios)

records = []
maxpower = 0
for k in range(6,11):
    C = complete_seed(k)
    assert [C.degree(i) for i in range(len(C))] == [3]*k + [1]*(k+2)
    DC = distances(C)
    controls = {}
    for h in heights:
        Q = quotient(DC,k,h)
        if h == 2:
            direct_check(C,k,h,Q)
        controls[h] = (Q, *bounds(Q))
        maxpower = max(maxpower, controls[h][3])

    eligible = 0
    subcubic = 0
    rows = {h: [] for h in heights}
    for H in nx.nonisomorphic_trees(k):
        if max(dict(H.degree()).values()) > 3:
            continue
        subcubic += 1
        S = seed(H)
        D = distances(S)
        leafdist = D[:k,k:]
        if np.any(leafdist.max(axis=1)-leafdist.min(axis=1) <= 1):
            continue
        eligible += 1
        for h in heights:
            Q = quotient(D,k,h)
            if eligible == 1 and h == 2:
                direct_check(S,k,h,Q)
            lo, hi, p, x = bounds(Q)
            QC, cl, cu, pc, xc = controls[h]
            maxpower = max(maxpower,p)
            lower, upper = lo-cu, hi-cl
            row = (lower, upper, lower/cu, upper/cl, k, h, edges(H), cl, cu, lo, hi)
            rows[h].append(row)
            records.append(row)
            if hi < cl:
                zt, lt, ut = compact_certificate(Q,x)
                zc, lc, uc = compact_certificate(QC,xc)
                if ut < lc:
                    print("REVERSAL", k,h,edges(H),"T vector",zt,"C vector",zc,
                          "U(T)",ut,"L(C)",lc)
                else:
                    print("REVERSAL", k,h,edges(H), "T vector = Q^p 1, p =",p,
                          "C vector = Q^p 1, p =",pc, "U(T)",hi,"L(C)",cl)
            elif lo <= cu:
                print("UNRESOLVED",k,h,edges(H),lower,upper)
    print("k, subcubic, eligible:",k,subcubic,eligible)
    for h in heights:
        r = rows[h]
        n = k+(k+2)*((1 << (h+1))-1)
        sep = F(int(controls[h][2]*1000)+1,1000)
        print(" h,n",h,n,"min gap bracket /1000",
              interval(min(t[0] for t in r),min(t[1] for t in r),1000),
              "separator",str(sep),"number with certified L(T)>separator",
              sum(t[9]>sep for t in r))

expanded = [r for r in records if r[5]]
print("Expanded comparisons:",len(expanded),"positive:",sum(r[0]>0 for r in expanded),
      "negative:",sum(r[1]<0 for r in expanded),"max power:",maxpower)
for label, idx in (("absolute",0),("relative",2)):
    r = min(expanded,key=lambda t:t[idx+1])
    print("Closest",label,"k,h,H",r[4:7],"C bracket /10^6",interval(r[7],r[8],10**6),
          "T bracket /10^6",interval(r[9],r[10],10**6),
          "global minimum bracket /10^8",
          interval(min(t[idx] for t in expanded),r[idx+1],10**8))
```
