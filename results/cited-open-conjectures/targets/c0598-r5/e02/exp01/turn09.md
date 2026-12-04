```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Glucose4

# Fix a cross-clique edge xp. Delete all neighbors of x except p.
# What remains is the leaf x, the clique {p}+S, and two cliques B,C.
# For EVERY v != x, guards x,v require a C4 among the two other
# cliques, missed by v; p itself cannot be a witness vertex.
# Test these obligations jointly, not just for newly introduced vertices.
# UNSAT at sizes s,b,c also excludes all componentwise smaller sizes:
# duplicating a vertex in S,B,C as a true twin preserves this projection.
def run(s,t,budget):
    S = tuple(range(2,2+s))
    B = tuple(range(2+s,2+s+t))
    C = tuple(range(2+s+t,2+s+2*t))
    x,p = 0,1
    A = (p,)+S
    V = (x,)+A+B+C
    side = {v:i for i,Z in enumerate(((x,),A,B,C)) for v in Z}
    fixed = {tuple(sorted((u,v))): side[u]==side[v]
             for u,v in combinations(V,2) if side[u]==side[v] or x in (u,v)}
    fixed[x,p] = True
    # Normalize the matching missed by x,p.
    for u in B[:2]+C[:2]:
        fixed[p,u] = False
    for i,j in product(range(2),repeat=2):
        fixed[B[i],C[j]] = i==j
    ids = {e:i for i,e in enumerate((e for e in combinations(V,2) if e not in fixed),1)}
    top = len(ids)
    cnf = []
    def lit(u,v,val):
        e = tuple(sorted((u,v)))
        return (fixed[e]==val if e in fixed else (ids[e] if val else -ids[e]))
    def conjunction(lits):
        if any(z is False for z in lits):
            return None
        return [z for z in lits if z is not True]

    def witnesses(v,Z,W):
        for u,w in combinations(Z,2):
            for h,k in permutations(W,2):
                req = [(v,q,False) for q in (u,w,h,k)]
                req += [(u,h,True),(w,k,True),(u,k,False),(w,h,False)]
                yield req
    for v in S+B+C:
        Z,W = ([B,C] if v in S else ([S,C] if v in B else [S,B]))
        choices = []
        for req in witnesses(v,Z,W):
            terms = conjunction([lit(*a) for a in req])
            if terms is None:
                continue
            top += 1
            choices.append(top)
            cnf.extend([[-top,z] for z in terms])
        cnf.append(choices)

    # Without x the only possible clique word is a permutation of AABBCC
    # in blocks. With x, the path starts at x,p, uses at most one more A
    # immediately after p, then uses B,C in blocks of one or two.
    def paths():
        for U,W,Z in permutations((A,B,C)):
            if U[0] > Z[0]:
                continue
            for a,b,c in product(permutations(U,2),permutations(W,2),permutations(Z,2)):
                yield a+b+c
        for W,Z in ((B,C),(C,B)):
            for b,c in product(permutations(W,2),permutations(Z,2)):
                yield (x,p)+b+c
            for a in S:
                for n1,n2 in ((1,2),(2,1)):
                    for b,c in product(permutations(W,n1),permutations(Z,n2)):
                        yield (x,p,a)+b+c
    ij = list(combinations(range(6),2))
    npath = 0
    for path in paths():
        terms = conjunction([lit(path[i],path[j],j==i+1) for i,j in ij])
        if terms is not None:
            cnf.append([-z for z in terms])
            npath += 1

    with Glucose4(bootstrap_with=cnf) as sol:
        sol.conf_budget(budget)
        ans = sol.solve_limited()
        if ans is not True:
            return ("UNSAT" if ans is False else "budget"),npath,None
        model = set(sol.get_model())
    adj = [0]*len(V)
    for u,v in combinations(V,2):
        val = fixed[u,v] if (u,v) in fixed else ids[u,v] in model
        if val:
            adj[u] |= 1<<v
            adj[v] |= 1<<u

    def induced_paths(last,allowed,steps):
        if steps==0:
            return 1
        moves = allowed & adj[last]
        rest = allowed & ~adj[last]
        total = 0
        while moves:
            bit = moves & -moves
            moves ^= bit
            total += induced_paths(bit.bit_length()-1,rest,steps-1)
        return total
    assert sum(induced_paths(v,((1<<len(V))-1)^(1<<v),5) for v in V)==0
    counts = []
    for v in A+B+C:
        Z,W = ([B,C] if v in A else ([S,C] if v in B else [S,B]))
        counts.append(sum(all(bool(adj[i]>>j&1)==val for i,j,val in req)
                          for req in witnesses(v,Z,W)))
    assert min(counts)>0
    return "SAT",npath,(adj,counts)

start = monotonic()
done = []
for t in range(3,8):
    for s in range(3,7):
        if monotonic()-start > 185:
            break
        if any(a<=s and b<=t for a,b in done):
            continue
        st,npath,model = run(s,t,12000)
        print("missed sizes (S,B,C)",(s,t,t),"result",st,
              "potential P6 clauses",npath,"elapsed",round(monotonic()-start,1),
              flush=True)
        if model:
            done.append((s,t))
            print("rooted projection only; adjacency masks:",model[0],
                  "C4 counts for guards (x,v), v=1,...:",model[1],flush=True)
print("minimal feasible sizes among completed tests:",done)
```
