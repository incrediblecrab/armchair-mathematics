```python
from itertools import combinations, permutations, product
from functools import lru_cache
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from time import monotonic

def mask(xs):
    return sum(1 << x for x in xs)

# For each number p of exposed near outgoing ports, the corresponding
# far entries form a p-subset of far A. Retain all matching indices
# actually reachable in A after d deletions. The reversed B calculation
# is identical. Intersecting masks concatenate to a real far path.
@lru_cache(None)
def signatures(n):
    V = range(n)
    subsets = [[mask(c) for c in combinations(V,k)] for k in range(4)]
    out = {(p,d): set() for p in range(4) for d in range(3)}
    for rows in product(*[[mask(c) for c in combinations([v for v in V if v!=u],3-(u<3))]
                          for u in V]):
        for d in range(3):
            for S in subsets[d]:
                r = [(rows[u] | (1<<u)) & ~S if not (S>>u)&1 else 0 for u in V]
                for i in V:
                    for j in V:
                        if r[j] >> i & 1:
                            r[j] |= r[i]
                unions = [0]
                for x in r:
                    unions += [m | (x & 7) for m in unions]
                for p in range(4):
                    out[p,d].update(unions[z] for z in subsets[p])
    return out

def far_cost(n):
    sig = signatures(n)
    table = []
    for p in range(4):
        row = []
        for q in range(4):
            row.append(min((d+e for d in range(3) for e in range(3-d)
                            if any(not (x&y) for x in sig[p,d] for y in sig[q,e])),
                           default=3))
        table.append(row)
    return table

def instance(n,cost):
    s = 2*n
    V,A,B = range(s), range(n), range(n,s)
    F = [[1]]
    nv = 1
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def add(*ls):
        if 1 not in ls:
            F.append([z for z in ls if z!=-1])
    def atmost(L,k):
        k -= L.count(1)
        L = [z for z in L if abs(z)!=1]
        if k<0:
            add()
        else:
            for c in combinations(L,k+1):
                add(*(-z for z in c))
    def exact(L,k):
        atmost(L,k)
        atmost([-z for z in L],len(L)-k)
    E = [[-1 if u==v else (1 if u<3 and v==n+u else -1) if u in A and v in B
          else fresh() for v in V] for u in V]
    O = [-1 if i in A else fresh() for i in V]
    I = [fresh() if i in A else -1 for i in V]
    exact(O,3); exact(I,3)
    for u in V:
        exact(E[u]+[O[u]],3 if u in A else 4)
        exact([r[u] for r in E]+[I[u]],4 if u in A else 3)

    pairs = list(product(B,A))
    choice = {uv:fresh() for uv in pairs}
    # Increasing triples (d,p,q) forbidden because adjacent far matched
    # entries/exits CANNOT be separated with <=2-d far deletions, even
    # after throwing out every far B->A arc. Only minimal triples matter.
    bad = [(d,p,q) for d,p,q in product(range(3),range(4),range(4)) if d+cost[p][q]>2]
    bad = [v for v in bad if not any(w!=v and all(i<=j for i,j in zip(w,v)) for w in bad)]
    def thresholds(L):
        h=[1]+[fresh() for _ in range(3)]
        for k in range(1,4):
            for c in combinations(L,k):
                add(h[k],*(-z for z in c))
        return h
    for (x,y),w in choice.items():
        U,T,W = [[fresh() for _ in V] for i in range(3)]
        for i in V:
            exact([U[i],T[i],W[i]],1)
        atmost(T,2)
        add(-w,U[x]); add(-w,W[y]); add(-w,E[x][y])
        for i,j in product(V,V):
            if (i,j)!=(x,y):
                add(-U[i],-E[i][j],-W[j])
        pc,qc=[],[]
        for j in B:
            z=fresh(); pc.append(z); add(-O[j],-U[j],z)
        for j in A:
            z=fresh(); qc.append(z); add(-I[j],-W[j],z)
        for vals in [(thresholds(T),thresholds(pc),thresholds(qc))]:
            for d,p,q in bad:
                add(-vals[0][d],-vals[1][p],-vals[2][q])

    # Necessary connectivity with both deletions local and the far
    # side intact. This is NOT a root-closure test involving a deleted root.
    for S in combinations(V,2):
        rem=[u for u in V if u not in S]
        for k in range(1,len(rem)):
            for U in combinations(rem,k):
                W=[v for v in rem if v not in U]
                add(*(O[u] for u in U),*(E[u][v] for u in U for v in W))
                add(*(I[u] for u in U),*(E[v][u] for u in U for v in W))

    # Orbit reduction just on selected arcs and ports, respecting the
    # three directed matching arcs. Encode lexicographically minimal image.
    for p,t,r in product(permutations(range(3)),permutations(range(3,n)),permutations(range(3,n))):
        g=p+t+tuple(n+i for i in p+r)
        if tuple(V)==g: continue
        left=list(choice.values())+O[n:]+I[:n]
        right=[choice[g[u],g[v]] for u,v in pairs]+[O[g[u]] for u in B]+[I[g[u]] for u in A]
        eq=1
        for l,h in zip(left,right):
            if l==h: continue
            add(-eq,-l,h)
            z=fresh()
            add(-eq,l,h,z); add(-eq,-l,-h,z)
            eq=z
    return F,nv,E,O,I,choice,bad

for n,far in [(4,5),(5,4)]:
    cost=far_cost(far)
    print("far A and B sizes",far,"least possible deletions to suppress all"
          " backbone paths (3 means >=3):",cost,flush=True)
    F,top,E,O,I,H,bad=instance(n,cost)
    print("near size",2*n,"minimal forbidden (local deletions,outports,inports)",bad,
          "base clauses",len(F),flush=True)
    for k in range(n, -1, -1):
        need=CardEnc.atleast(list(H.values()),bound=k,top_id=top,encoding=EncType.seqcounter).clauses
        st=monotonic()
        with Glucose4(bootstrap_with=F+need) as sol:
            sol.conf_budget(180000)
            ans=sol.solve_limited()
            print("near size",2*n,"at least",k,"SAT",ans,"conflicts",sol.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-st,2),flush=True)
            if ans:
                model={v for v in sol.get_model() if v>0}
                def value(L):
                    return mask(i for i,z in enumerate(L) if z in model)
                print("attaining OPTIMISTIC side (rows,O,I)",(tuple(map(value,E)),value(O),value(I)),
                      "selected",[p for p,v in H.items() if v in model],flush=True)
                break
```
