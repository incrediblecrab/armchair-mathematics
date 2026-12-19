```python
from collections import Counter
from functools import cache
from itertools import accumulate, combinations, permutations, product
import networkx as nx

def cycles(p):
    seen, ans = set(), []
    for i in range(len(p)):
        if i not in seen:
            C = []
            while i not in seen:
                C.append(i)
                seen.add(i)
                i = p[i]
            ans.append(C)
    return ans

@cache
def monomials(lengths, N):
    # Fixed monomials with support exactly this face: positive exponent on each cycle.
    p = [1] + [0]*N
    for l in lengths:
        a = [0]*(N+1)
        for m in range(l,N+1):
            a[m] = p[m-l] + a[m-l]
        p = a
    return tuple(p)

def determinant(num, den, N):
    p = [1] + [0]*N
    for l,s in num:
        for i in range(N,l-1,-1):
            p[i] -= s*p[i-l]
    for l,s in den:
        for i in range(l,N+1):
            p[i] += s*p[i-l]
    return p

def sectors(label, K, N, elements, h, orbit_count, expected):
    V = sorted(set().union(*K))
    index = {v:i for i,v in enumerate(V)}
    faces = {frozenset(index[v] for v in J)
             for F in K for j in range(len(F)+1) for J in combinations(F,j)}
    zero, shifted = [0]*(N+1), [0]*(N+1)
    for act,num,den,boxfix in elements:
        pi = [index[act(v)] for v in V]
        cy = cycles(pi)
        signatures = Counter(
            tuple(sorted(len(C) for C in cy if C[0] in F))
            for F in faces if all(pi[i] in F for i in F))
        sr = [0]*(N+1)
        for lengths,w in signatures.items():
            for j,a in enumerate(monomials(lengths,N)):
                sr[j] += w*a
        det = determinant(num,den,N)
        trace = [sum(det[j]*sr[m-j] for j in range(m+1)) for m in range(N+1)]
        assert trace[0] == trace[-1] == 1
        for j,a in enumerate(trace):
            zero[j] += a
            shifted[j] += boxfix*a
    order = len(elements)
    assert all(v%order == 0 for v in zero+shifted)
    zero = [v//order for v in zero]
    shifted = [v//order for v in shifted]
    assert min(zero)>=1 and min(shifted)>=orbit_count
    contribution = [(zero[j] if j<=N else 0) +
                    (shifted[j-h] if h<=j<=h+N else 0) for j in range(len(expected))]
    residual = [a-b for a,b in zip(expected,contribution)]
    assert min(residual)>=0
    print(label, "|G|",order,"zero-box invariants",zero,
          "diagonal-box invariants before shift",shifted if orbit_count else [],
          "other invariants",residual,flush=True)

def triple(n, expected):
    V = [v for v in product(range(2),repeat=n) if sum(v)==n//2 and all(
        1<=sum(v[(i+j)%n] for j in range(3))<=2 for i in range(n))]
    pref = {v:tuple(accumulate(v)) for v in V}
    graph = nx.Graph()
    graph.add_nodes_from(V)
    for u,v in combinations(V,2):
        delta = [a-b for a,b in zip(pref[u],pref[v])]
        if max(delta)-min(delta)<=1:
            graph.add_edge(u,v)
    def strips(v):
        t = [sum(v[(i+j)%n] for j in range(3)) for i in range(n)]
        return [v[i] if i%2==0 else 1-v[i] for i in range(n)] + [
            t[i]-1 if i%2==0 else 2-t[i] for i in range(n)]
    ell = {v:strips(v) for v in V}
    K = set()
    for i,j in product(range(2*n),repeat=2):
        graph_ij = graph.subgraph([v for v in V if ell[v][i]==0 and ell[v][j]==1])
        K.update(frozenset(F) for F in nx.find_cliques(graph_ij) if len(F)==n-2)
    elements = []
    for s,k,c in product((1,-1),range(n),range(2)):
        p = tuple((s*i+k)%n for i in range(n))
        def act(v,p=p,c=c):
            return tuple(v[i]^c for i in p)
        num = [(len(C),(-1)**(c*len(C))) for C in cycles(p)]
        den = [(1,(-1)**c),(1,(-1)**(k+c))]
        elements.append((act,num,den,0))
    sectors(f"triple n={n}",K,n-2,elements,0,0,expected)

def thin(n,r,q, expected):
    k, N = 2*r,(n-1)*(2*r-1)
    K = set()
    for omit in product(range(n),repeat=k):
        A = [tuple(j for j in range(k) if omit[j]!=i) for i in range(n)]
        if not all(A):
            continue
        def extend(p,path):
            path = path+[tuple(A[i][x] for i,x in enumerate(p))]
            if len(path)==N:
                K.add(frozenset(path))
            else:
                for i,x in enumerate(p):
                    if x+1<len(A[i]):
                        extend(p[:i]+(x+1,)+p[i+1:],path)
        extend((0,)*n,[])
    elements = []
    for perm,rev in product(permutations(range(n)),range(2)):
        def act(v,p=perm,c=rev):
            return tuple(k-1-v[i] if c else v[i] for i in p)
        def row_factors(l):
            return ([(l,1)]*(r-1)+[(l,-1)]*r if rev and l%2 else [(l,1)]*(k-1))
        num = [a for C in cycles(perm) for a in row_factors(len(C))]
        boxfix = int(q%2==0) if rev else q-1
        elements.append((act,num,row_factors(1),boxfix))
    sectors(f"thin n,r,q={n,r,q}",K,N,elements,r,q//2,expected)

triple(6,[1,1,4,1,1])
triple(8,[1,3,13,15,13,3,1])
thin(2,2,3,[1,4,16,23,12,2])
thin(3,2,4,[1,8,173,1237,3426,3426,1272,150,6])
```
