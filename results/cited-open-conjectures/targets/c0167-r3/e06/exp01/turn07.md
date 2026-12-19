```python
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from collections import Counter, defaultdict
import networkx as nx
import sympy as sp

M = 1 << 24
x = sp.Symbol("x")

def charpoly(n, edges):
    A = [[0]*n for _ in range(n)]
    for u,v in edges:
        A[u][v] = A[v][u] = 1
    return tuple(map(int, sp.Matrix(A).charpoly(x).all_coeffs()))

def above(poly, a, b):
    # Descartes is exact for this real-rooted polynomial. Shift by a/b;
    # zero coefficients, including those from roots at the threshold, are skipped.
    out, bp = [1], 1
    for c in poly[1:]:
        bp *= b
        out = ([1] + [out[i]+a*out[i-1] for i in range(1,len(out))]
               + [a*out[-1]+c*bp])
    signs = [z > 0 for z in out if z]
    return sum(s != t for s,t in zip(signs,signs[1:]))

# Generate the connected cores independently of the atlas. Every connected
# graph has a vertex whose removal leaves a connected graph.
graphs = [nx.empty_graph(1)]
cores = {}
for k in range(2,7):
    buckets = defaultdict(list)
    for G in graphs:
        for mask in range(1,1 << (k-1)):
            H = G.copy()
            H.add_edges_from((i,k-1) for i in range(k-1) if mask >> i & 1)
            key = tuple(sorted(d for _,d in H.degree()))
            if not any(nx.is_isomorphic(H,J) for J in buckets[key]):
                buckets[key].append(H)
    graphs = [G for bucket in buckets.values() for G in bucket]
    cores[k] = [(tuple(G.edges()),charpoly(k,G.edges())) for G in graphs]
print("Independently generated core counts:", {k:len(v) for k,v in cores.items()}, flush=True)

counts, profiles, results = Counter(), 0, []
for n in range(5,11):
    Lcap = min(Q(57,16),Q(n-1,2))
    t0 = Q(isqrt((n-1)*M*M),M)-1
    for m in range(n-1, (Lcap*(Lcap+1)).__ceil__()):
        q = max(t0,Q(m)/Lcap-1)
        for k in range(2,n//2+1):
            j = n-k
            if k-1 <= q:
                continue
            assert j <= 6
            cross = [(u,v) for u in range(k) for v in range(k,n)]
            for i,(e,P) in enumerate(cores[k]):
                if not above(P,q.numerator,q.denominator):
                    continue
                for h,(f,F) in enumerate(cores[j]):
                    if (k == j and h < i) or not above(F,q.numerator,q.denominator):
                        continue
                    r = m-len(e)-len(f)
                    if not 1 <= r <= k*j:
                        continue
                    profiles += 1
                    base = e + tuple((u+k,v+k) for u,v in f)
                    for add in combinations(cross,r):
                        E = base+add
                        ds = [0]*n
                        for u,v in E:
                            ds[u] += 1
                            ds[v] += 1
                        products = Counter(ds[u]*ds[v] for u,v in E)
                        rl = ru = 0
                        for z,num in products.items():
                            a = isqrt(M*M//z)
                            rl += num*a
                            ru += num*(a + (a*a*z != M*M))
                        Pfull = charpoly(n,E)
                        lo,hi = -(max(ds)+1)*M,max(ds)*M
                        while hi-lo > 1:
                            mid = (lo+hi)//2
                            if above(Pfull,mid,M) >= 2:
                                lo = mid
                            else:
                                hi = mid
                        # Exact enclosure of M*(R-lambda_2-1).
                        results.append((rl-hi-M,ru-lo-M,n,E,Pfull,products))
                        counts[n] += 1

assert profiles == 150 and len(results) == 8251
lower,upper = min(r[0] for r in results),min(r[1] for r in results)
print("Core profiles:",profiles,"completions by order:",dict(sorted(counts.items())))
print("Minimum conjecture slack enclosed in:", Q(lower,M), Q(upper,M))
print("Completions not certified strictly positive:",sum(r[0]<=0 for r in results))

contenders = [r for r in results if r[0]<=upper]
def rebuild(r):
    G = nx.empty_graph(r[2])
    G.add_edges_from(r[3])
    return G
r = contenders[0]
print("Possible minimizers:",len(contenders),
      "all isomorphic:",all(nx.is_isomorphic(rebuild(r),rebuild(s)) for s in contenders))
print("Representative n and edges:",r[2],r[3])
print("Characteristic polynomial:",sp.factor(sp.Poly.from_list(r[4],x).as_expr()))
print("Edge degree-product multiplicities:",dict(sorted(r[5].items())))
```
