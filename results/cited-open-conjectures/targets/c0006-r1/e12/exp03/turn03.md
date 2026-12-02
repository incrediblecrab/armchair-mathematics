```python
from itertools import combinations, product
from collections import Counter
from math import comb
from time import monotonic
import random
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

start = monotonic()
N = 31
V = range(N)
E = list(combinations(V, 2))
by_span = sorted(E, key=lambda e: e[1]-e[0])
rng = random.Random(3158)

# Search the same two-matching problem with circular blue-clique
# partitions as guides. An avoider here settles the downward question;
# UNSAT here excludes only the specified partition.
def instance(sizes, cut):
    labels = [i for i,n in enumerate(sizes) for _ in range(n)]
    labels = labels[cut:] + labels[:cut]
    groups = [[x for x in V if labels[x] == i] for i in range(5)]
    pool = IDPool(start_from=2)
    C = [[1]]
    T, B = 1, -1

    def clause(*xs):
        s = set(xs)
        if T not in s and not any(-a in s for a in s):
            C.append(sorted(s-{B}))

    cache = {}
    def either(*xs):
        s = frozenset(x for x in xs if x != B)
        if T in s or any(-x in s for x in s):
            return T
        if not s:
            return B
        if len(s) == 1:
            return next(iter(s))
        if s not in cache:
            z = cache[s] = pool.id()
            C.append([-z, *sorted(s)])
            C.extend([z, -x] for x in sorted(s))
        return cache[s]

    def both(*xs):
        return -either(*(-x for x in xs))

    R = {}
    for i,j in E:
        d = (labels[i]-labels[j]) % 5
        R[i,j] = B if d == 0 else pool.id() if d in (1,4) else T

    def r(i,j):
        return R[min(i,j),max(i,j)]

    # A red MC5 must visit each clique exactly once in circular order,
    # even when the linear cut splits clique 0. Consequently non-neighbour
    # clique pairs can be made fully red without creating such a cycle.
    left = {(a,c): either(*(both(r(a,b),r(b,c)) for b in groups[1]))
            for a,c in product(groups[0],groups[2])}
    right = {(c,e): either(*(both(r(c,d),r(d,e)) for d in groups[3]))
             for c,e in product(groups[2],groups[4])}
    for a,c,e in product(groups[0],groups[2],groups[4]):
        clause(-left[a,c], -right[c,e], -r(a,e))

    # H stores prefix existence aggregated outwards; J stores suffix
    # existence aggregated inwards. All gates are equivalences.
    F,Q,H,J = [{}],[{}],[{}],[{}]
    for t in range(1,7):
        f,q,h,jj = {},{},{},{}
        for i,j in E:
            blue = -R[i,j]
            f[i,j] = blue if t==1 else both(blue, H[-1].get(
                (i-1,j) if t%2==0 else (i,j+1), B))
            q[i,j] = blue if t==1 else both(blue, J[-1].get(
                (i,j-1) if t%2==0 else (i+1,j), B))
        for i,j in reversed(by_span):
            h[i,j] = either(f[i,j], h.get((i-1,j) if t%2 else (i,j+1), B))
        for i,j in by_span:
            jj[i,j] = either(q[i,j], jj.get((i,j-1) if t%2 else (i+1,j), B))
        F.append(f); Q.append(q); H.append(h); J.append(jj)

    for forward,tab in [(True,F),(False,Q)]:
        inc = [[] for _ in V]
        out = [[] for _ in V]
        for (i,j), u in tab[6].items():
            blockers = ([R[i,h] for h in range(i+1,j)] if forward else
                        [R[h,j] for h in range(i)])
            if B in blockers or u == B:
                continue
            z = pool.id()
            for w in set([u,*blockers]):
                clause(-z,w)
            inc[i].append(z); inc[j].append(z); out[i].append(z)
        for xs in inc:
            if len(xs)>1:
                C.extend(CardEnc.atmost(xs,1,vpool=pool,
                         encoding=EncType.seqcounter).clauses)
        marks = [either(*xs) for xs in out if xs]
        if len(marks)<5:
            C.append([])
        else:
            C.extend(CardEnc.atleast(marks,5,vpool=pool,
                     encoding=EncType.seqcounter).clauses)

    # Saturate the earlier AP8 cut loop. Every clause joins two witnesses
    # with strictly nested edges, hence is entailed by AP8 avoidance.
    for t in (1,3,6):
        for (i,j),u in F[t].items():
            v = J[7-t].get((i+1,j) if t%2 else (i,j-1), B)
            clause(-u,-v)
    return C,R

def certify(red):
    s = ''.join('1' if red[e] else '0' for e in E)
    print("CANDIDATE lex pairs 1=red",s,flush=True)
    A = [[False]*N for _ in V]
    for (i,j),v in red.items():
        A[i][j] = A[j][i] = v
    nr = sum(A[a][b] and A[b][c] and A[c][d] and A[d][e] and A[e][a]
             for a,b,c,d,e in combinations(V,5))
    nb = sum(not(A[a][h] or A[h][b] or A[b][g] or A[g][c] or
                 A[c][f] or A[f][d] or A[d][e])
             for a,b,c,d,e,f,g,h in combinations(V,8))
    print("direct counts red",nr,"/",comb(N,5),"blue",nb,"/",comb(N,8),flush=True)
    assert (nr,nb)==(0,0)
    W = [{},{}]
    for a,b,c,d,e,f,g in combinations(V,7):
        for t,(key,path) in enumerate((((d,e),(a,g,b,f,c,e,d)),
                                       ((a,g),(g,a,f,b,e,c,d)))):
            if key not in W[t] and all(not A[x][y] for x,y in zip(path,path[1:])):
                assert (all(A[d][h] for h in range(d+1,e)) if t==0
                        else all(A[h][g] for h in range(a)))
                W[t][key]=path
    for t,w in enumerate(W):
        G=nx.Graph()
        G.add_edges_from(w)
        M=sorted(tuple(sorted(e)) for e in nx.max_weight_matching(G,maxcardinality=True))
        assert len(M)>=5
        print(("forward","reverse")[t],"matching number",len(M),"witnesses",
              [tuple(v+1 for v in w[e]) for e in M[:5]],flush=True)

profiles = [p for p in product(range(3,8),repeat=5) if sum(p)==N]
preferred = [(5,7,7,7,5),(4,7,7,7,6),(6,7,7,7,4),(3,7,7,7,7),
             (7,7,7,7,3),(6,6,7,6,6)]
rng.shuffle(profiles)
profiles = preferred+[p for p in profiles if p not in preferred]
whole = [(p,0) for p in profiles]
split = [(p,c) for p in profiles for c in range(1,p[0])]
rng.shuffle(split)
print("partition cases whole/split",len(whole),len(split),flush=True)

stats = Counter()
unknown = []
def attempt(p,c,budget):
    C,R=instance(p,c)
    with Glucose4(bootstrap_with=C) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans:
            m=set(s.get_model())
            print("SAT sizes",p,"cut",c,"clauses",len(C),flush=True)
            certify({e:x in m for e,x in R.items()})
        return ans

for p,c in whole+split:
    if monotonic()-start>267:
        break
    ans=attempt(p,c,3500)
    stats[("split" if c else "whole",str(ans))]+=1
    if ans:
        break
    if ans is None:
        unknown.append((p,c))
    if sum(stats.values())%50==0:
        print("progress",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
else:
    for p,c in unknown:
        if monotonic()-start>267:
            break
        ans=attempt(p,c,45000)
        stats[("retry",str(ans))]+=1
        if ans:
            break
print("results",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
```
