```python
from itertools import combinations, product
from hashlib import sha256
from time import monotonic
from pysat.solvers import Glucose4, Minisat22

# Independent replay: allow far-port deletions explicitly in every shore.
# No acyclicity encoding and no assumption that the interior is 3-connected.
def instance(a, b, x, y):
    s = a + b
    A, B, V, N = range(a), range(a, s), range(s), range(s+1)
    nvar = 1
    F = [[1]]
    def fresh():
        nonlocal nvar
        nvar += 1
        return nvar
    def add(*ls):
        if 1 in ls:
            return
        F.append([z for z in ls if z != -1])
    def atmost(ls, k):
        ls = list(ls)
        k -= ls.count(1)
        ls = [z for z in ls if abs(z) != 1]
        if k < 0:
            add()
        else:
            for c in combinations(ls, k+1):
                add(*(-z for z in c))
    def exact(ls, k):
        ls = list(ls)
        atmost(ls, k)
        atmost([-z for z in ls], len(ls)-k)

    E = [[-1 if u == v else (1 if u < 2 and v == a+u else -1)
          if u in A and v in B else fresh() for v in N] for u in N]
    O, I = [E[u][s] for u in V], E[s][:s]
    for u in A:
        exact(E[u], 3)
        column = [E[v][u] for v in N]
        if a == b:
            exact(column, 4)
        else:
            atmost([-z for z in column], len(column)-4)
    for u in B:
        exact([E[v][u] for v in N], 3)
        exact(E[u], 4)
    for group, k in [(O[:a],x),(O[a:],3-x),(I[:a],3-y),(I[a:],y)]:
        exact(group,k)
    # Necessary closure cuts: after deleting both internal matching tails,
    # A needs an exit to the root. Reverse after deleting both matching heads.
    add(*O[2:a])
    add(*I[a+2:])
    # Stable descending sort of the two-bit colors; never independently
    # permute the two B vertices whose matching partners were sorted in A.
    for u,v in [(0,1)] + [(i,i+1) for i in range(2,a-1)] + [(i,i+1) for i in range(a+2,s-1)]:
        for i,j in product(range(4), repeat=2):
            if i < j:
                add(*[-z if val else z for z,val in
                      [(O[u],i>>1),(I[u],i&1),(O[v],j>>1),(I[v],j&1)]])

    # An owner is a high endpoint whose witness puts the far side on
    # the OTHER endpoint's shore. In the splice to the reversed copy
    # two witnesses cannot use the same slot (their far shores overlap);
    # a heavy crossing already occupies the corresponding port's slot.
    owner = {}
    for u in B:
        for v in A:
            p, q = fresh(), fresh()
            owner[u,v], owner[v,u] = p,q
            add(-p,E[u][v]); add(-q,E[u][v])
            add(-E[u][v],p,q); add(-p,-q)
    H = [[fresh() for j in V] for i in V]
    T = [[fresh() for j in V] for i in V]
    for i in V:
        rev = i in A
        ports = I if rev else O
        partners = B if rev else A
        # The lower bound on h equals the number of unblocked slots.
        exact([ports[i]] + [owner[i,j] for j in partners], 1)
        h, t = H[i], T[i]
        add(ports[i],h[i])
        add(ports[i],*(h[j] for j in V if j != i))
        costs = []
        for j in V:
            cost = fresh()
            add(-h[j],-ports[j],cost)
            add(-cost,h[j]); add(-cost,ports[j])
            add(-h[j],-t[j])
            add(-ports[i],-h[j]); add(-ports[i],-t[j])
            costs.append(cost)
        # Exact split-witness budget, without moving any local port.
        atmost(t+costs,2)
        for j in partners:
            add(-owner[i,j],-h[j]); add(-owner[i,j],-t[j])
        for u,v in product(V, repeat=2):
            e = E[v][u] if rev else E[u][v]
            if e != -1:
                extra = [owner[i,v]] if u == i and v in partners else []
                add(-h[u],-e,h[v],t[v],*extra)

    # Disjointness on the private vertices at a shared endpoint. H is the
    # near shore; its private complement excluding T is the far shore.
    for i in V:
        J = list(B if i in A else A)
        for j,k in combinations(J,2):
            for v in V:
                add(-owner[j,i],-owner[k,i],-H[j][v],-H[k][v])
        for j,k in product(J,repeat=2):
            if j != k:
                for v in V:
                    add(-owner[i,j],-owner[k,i],-H[k][v],H[i][v],T[i][v])

    # Exact closure connectivity via directed cuts, from first principles.
    for S in combinations(N,2):
        rem = [v for v in N if v not in S]
        for k in range(2,len(rem)//2+1):
            for U in combinations(rem,k):
                W = [v for v in rem if v not in U]
                if len(U) == len(W) and rem[0] not in U:
                    continue
                add(*(E[u][v] for u in U for v in W))
                add(*(E[v][u] for u in U for v in W))
    return F,E

# Verify each learned clause with unit propagation only, using a different
# implementation. Deletions can be ignored for a RUP proof. A fingerprint
# is printed only if the empty clause is itself verified.
def verify(F, proof):
    n = 0
    digest = sha256()
    with Minisat22(bootstrap_with=F) as ck:
        for line in list(proof)+["0"]:
            if line.startswith("d"):
                continue
            ls = list(map(int,line.split()))
            assert ls.pop() == 0
            ok,_ = ck.propagate(assumptions=[-z for z in ls])
            if ok:
                return False,n,line[:100]
            n += 1
            digest.update((line+"\n").encode())
            if not ls:
                return True,n,digest.hexdigest()[:20]
            ck.add_clause(ls)
    raise AssertionError("no contradiction")

order = [(5,6,2,3)] + [(a,b,x,y) for a,b in [(5,5),(5,6)]
                         for x,y in product(range(1,4),repeat=2)
                         if (a!=b or x<=y) and x+y<6 and (a,b,x,y)!=(5,6,2,3)]
for par in order:
    start = monotonic()
    F,E = instance(*par)
    with Glucose4(bootstrap_with=F, with_proof=True) as sol:
        sol.conf_budget(60000)
        ans = sol.solve_limited()
        if ans is False:
            result = verify(F,sol.get_proof())
        elif ans is True:
            pos = set(z for z in sol.get_model() if z>0)
            result = ("closure rows",tuple(sum(1<<j for j,z in enumerate(r) if z in pos) for r in E))
        else:
            result = "budget, not an exclusion"
        print(par,"clauses",len(F),"SAT",ans,"RUP check / model",result,
              "conflicts",sol.accum_stats()["conflicts"],"seconds",round(monotonic()-start,2),flush=True)
```
