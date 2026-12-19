```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from shutil import which

print("Native compiler for the larger independent enumeration:", which("c++") or which("g++"), flush=True)

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def fourcolor(H, S):
    classes = [0]*4
    def search(R, used):
        if not R:
            return tuple(classes)
        v = max(bits(R), key=lambda x: (sum(bool(H[x]&c) for c in classes),
                                         (H[x]&R).bit_count()))
        t = 1 << v
        for c in range(min(used+1, 4)):
            if not H[v] & classes[c]:
                classes[c] ^= t
                w = search(R ^ t, max(used, c+1))
                if w is not None:
                    return w
                classes[c] ^= t
        return None
    return search(S, 0)

def flex(H, inc, future):
    n = len(H)
    var = lambda i,c: 1+5*i+c  # c=0 means ordinary color 1
    with Solver(name="g3") as s:
        for i in range(n):
            s.add_clause([var(i,c) for c in range(5)])
            for c,d in combinations(range(5), 2):
                s.add_clause([-var(i,c),-var(i,d)])
        for v,(i,j) in enumerate(inc):
            s.add_clause([-var(i,0),-var(j,0)])
            if v in future:
                s.add_clause([var(i,0),var(j,0)])
        for i in range(n):
            for j in bits(H[i] >> (i+1)):
                k = j+i+1
                for c in range(1,5):
                    s.add_clause([-var(i,c),-var(k,c)])
        if not s.solve():
            return None
        m = set(s.get_model())
        return tuple(next(c+1 for c in range(5) if var(i,c) in m) for i in range(n))

def run(a,b):
    n = a+b
    A = (1<<a)-1
    B = ((1<<b)-1)<<a
    allv = A|B
    succ = [(i+1)%a for i in range(a)] + [a+(i+1)%b for i in range(b)]
    pred = [succ.index(i) for i in range(n)]
    inc = [(i,pred[i]) for i in range(n)]
    norm = lambda i,j: (min(i,j),max(i,j))
    cy = [norm(i,succ[i]) for i in range(n)]
    E = [e for e in combinations(range(n),2) if e not in cy]
    index = {e:i for i,e in enumerate(E)}
    incident = [[] for _ in range(n)]
    for k,(i,j) in enumerate(E):
        incident[i].append((j,k))
    def matchings(U, m=0, joins=0):
        if not U:
            if joins >= 2:
                yield m
            return
        t = U & -U
        i = t.bit_length()-1
        U ^= t
        yield from matchings(U,m,joins)
        for j,k in incident[i]:
            if U>>j & 1:
                yield from matchings(U^(1<<j),m|(1<<k),joins+(i<a<=j))
    def dihedral(l):
        return [tuple((d*i+r)%l for i in range(l)) for d in (1,-1) for r in range(l)]
    group = []
    for p in dihedral(a):
        for q in dihedral(b):
            maps = [p+tuple(a+x for x in q)]
            if a==b:
                maps.append(tuple(a+x for x in p)+q)
            for g in maps:
                group.append([1<<index[norm(g[i],g[j])] for i,j in E])
    Sm = []
    for d in range(n):
        U, l, v = (A,a,d) if d<a else (B,b,d)
        O = 0
        for _ in range(l//2):
            v = succ[v]
            O |= 1<<v
            v = succ[v]
        Sm.append(U^O)
    seen = set()
    counts = Counter()
    example = {}
    for m in matchings(allv):
        counts["labelled"] += 1
        if m in seen:
            continue
        K = tuple(bits(m))
        seen.update(sum(g[k] for k in K) for g in group)
        counts["profiles"] += 1
        M = tuple(E[k] for k in K)
        J = [(p,q) for p,q in M if p<a<=q]
        F = sorted(set(range(n))-{v for e in M for v in e})
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(cy+list(M)+[(v,n+k) for k,v in enumerate(F)])
        L = nx.line_graph(G)
        H = []
        for i,e in enumerate(cy):
            near = set(map(lambda f: norm(*f), nx.single_source_shortest_path_length(L,e,cutoff=2)))
            H.append(sum(1<<j for j,f in enumerate(cy) if j!=i and f in near))
        def verify(w):
            assert all(w[i]!=w[j] for i,j in inc)
            assert all(1 in (w[i],w[j]) for v,(i,j) in enumerate(inc) if v in F)
            assert all(w[i]==1 or w[i]!=w[j] for i in range(n) for j in bits(H[i]))
        good = bad = 0
        for p,q in J:
            for r,s in J:
                if p==r:
                    continue
                S = Sm[p]|Sm[s]
                for U,d,othermate in ((A,p,r),(B,s,q)):
                    X = [i for i in inc[othermate] if S>>i&1]
                    assert len(X)==1
                    x = X[0]
                    assert (H[x]&S&~U).bit_count()<=3
                    for i in bits(S&U):
                        assert (H[i]&S).bit_count() <= 4+(i==x)
                        assert (H[i]&S&U).bit_count() <= 4-(i in inc[d])
                    # The cyclic sequence minus x is connected, even on a triangle.
                    seq = list(bits(S&U))
                    assert all(H[i]>>j&1 for i,j in zip(seq,seq[1:]+seq[:1]))
                def core(T):
                    while T:
                        Q = sum(1<<i for i in bits(T) if (H[i]&T).bit_count()>=4)
                        if Q==T:
                            break
                        T=Q
                    return T
                C = core(S)
                assert C in (0,S)
                if C:
                    assert all(not core(S^(1<<i)) for i in bits(S))
                counts["choices"] += 1
                w = fourcolor(H,S)
                if w is None:
                    bad += 1
                    example.setdefault("fixed failure",(M,F,p,s))
                else:
                    good += 1
                    verify(tuple(next((c+2 for c in range(4) if w[c]>>i&1),1) for i in range(n)))
        counts["bad choices"] += bad
        if good and bad:
            counts["mixed profiles"] += 1
        if not good:
            counts["fixed misses"] += 1
            w = flex(H,inc,F)
            if w is None:
                counts["flex misses"] += 1
                example.setdefault("flex failure",(M,F))
            else:
                verify(w)
                example.setdefault("flex rescue",(M,F,w))
    assert len(seen)==counts["labelled"]
    print((a,b),dict(counts),example,flush=True)

for total in (6,8,10,12):
    for a in range(3,total//2+1,2):
        run(a,total-a)
```
