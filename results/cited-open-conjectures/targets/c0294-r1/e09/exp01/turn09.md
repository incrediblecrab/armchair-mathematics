```python
from itertools import combinations, permutations
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

def replay(F, proof):
    n = 0
    digest = sha256()
    with Minisat22(bootstrap_with=F) as db:
        for line in list(proof) + ["0"]:
            words = line.split()
            if words[0] == "d":
                continue
            nums = list(map(int, words))
            assert nums[-1] == 0 and 0 not in nums[:-1]
            c = nums[:-1]
            ok, _ = db.propagate(assumptions=[-x for x in c])
            assert not ok, ("non-RUP clause", n, c)
            digest.update((" ".join(words)+"\n").encode())
            n += 1
            if not c or not db.add_clause(c, no_return=False):
                return n, digest.hexdigest()[:16]
    raise AssertionError("missing contradiction")

def triple(sizes):
    n = sum(sizes)
    V = range(n)
    blocks = [tuple(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(3)]
    nxt = {u:C[(i+1)%len(C)] for C in blocks for i,u in enumerate(C)}
    pool = IDPool()
    F = []
    def cap(xs,k):
        if k<len(xs):
            F.extend(CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    h = {}
    for u,v in combinations(V,2):
        h[u,v] = h[v,u] = pool.id()
    for u in V:
        F.append([-h[u,nxt[u]]])
        cap([h[u,v] for v in V if u!=v],2)
    for u,v,w in combinations(V,3):
        a,b,c = h[u,v],h[v,w],h[w,u]
        F.extend(([-a,-b,c],[-b,-c,a],[-c,-a,b]))
    e = {}
    for j in range(3):
        A,B = blocks[j],blocks[(j+1)%3]
        rev,holes = [],[]
        for u in A:
            for v in B:
                x,y,z = pool.id(),pool.id(),h[u,v]
                e[u,v],e[v,u] = x,y
                F.extend(([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
                rev.append(y)
                holes.append(z)
        cap(rev+[-x for x in holes],len(holes))

    # Build every reconnection clause from explicit directed cycle(s);
    # verify it visits exactly the union being merged before adding it.
    def forbid(labels, *cuts):
        verts = set().union(*(blocks[j] for j in labels))
        succ = {u:nxt[u] for u in verts}
        cross = []
        for u,v in cuts:
            assert u in verts and v in verts and (u,v) in e
            succ[u] = v
            cross.append(-e[u,v])
        start = min(verts)
        path,u = set(),start
        while u not in path:
            path.add(u)
            u = succ[u]
        assert path==verts and u==start
        F.append(cross)

    for j in range(3):
        k = (j+1)%3
        A,B = blocks[j],blocks[k]
        for u in A:
            for v in B:
                forbid((j,k),(u,nxt[v]),(v,nxt[u]))
        for i,k1 in combinations(A,2):
            for j1,l in combinations(B,2):
                for s,t in ((j1,l),(l,j1)):
                    forbid((j,k),(i,nxt[s]),(k1,nxt[t]),(t,nxt[i]),(s,nxt[k1]))
    for a in blocks[0]:
        for b in blocks[1]:
            for c in blocks[2]:
                for i,j,k in ((a,b,c),(a,c,b)):
                    forbid(range(3),(i,nxt[j]),(j,nxt[k]),(k,nxt[i]))
    A,B = blocks[:2]
    for u in A:
        for v in B:
            F.append([-h[u,v],h[A[0],B[0]]])

    extra = 0
    if sizes==(3,3,3):
        # Exhaustive, solver-independent list of additional reconnections.
        for perm in permutations(range(1,n)):
            path = (0,)+perm
            steps = list(zip(path,path[1:]+(0,)))
            if all(v==nxt[u] or (u,v) in e for u,v in steps):
                cuts = [(u,v) for u,v in steps if v!=nxt[u]]
                if len(cuts)>3:
                    forbid(range(3),*cuts)
                    extra += 1
    with Glucose4(bootstrap_with=F, with_proof=True) as sat:
        assert sat.solve() is False, sizes
        proof = sat.get_proof()
    steps,digest = replay(F,proof)
    print(sizes,"verified UNSAT; extra cycle clauses, CNF clauses, RUP steps, hash:",
          extra,len(F),steps,digest,flush=True)
    return steps

begin = monotonic()
cases = [s for s in __import__("itertools").combinations_with_replacement(range(3,10),3)
         if sum(s)<=12 or sum(s)==15]
steps = sum(triple(s) for s in cases)
print("checked all",len(cases),"triangle types;",steps,"RUP steps; elapsed",
      round(monotonic()-begin,2))
```
