```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Target finite branches: fix a robber component Q, but solve for BOTH
# boundary neighborhoods. No negative result here is an order-unbounded closure.
def bits(x):
    while x:
        t = x & -x
        yield t.bit_length()-1
        x ^= t

def game(A, q):
    n = len(A)
    Q = (1 << q)-1
    cl = [a | 1<<i for i,a in enumerate(A)]
    C = list(combinations_with_replacement(range(n), 2))
    ix = {c:i for i,c in enumerate(C)}
    moves = [sorted({ix[min(x,y),max(x,y)] for x in bits(cl[a]) for y in bits(cl[b])})
             for a,b in C]
    rows = [Q & ~(cl[a]|cl[b]) for a,b in C]
    hist = [sum(x.bit_count() for x in rows)]
    while True:
        sup = []
        for row in rows:
            t = 0
            for v in bits(row):
                t |= cl[v]
            sup.append(t & Q)
        out = []
        for row,ds in zip(rows,moves):
            for d in ds:
                row &= sup[d]
                if not row:
                    break
            out.append(row)
        if out == rows:
            return ix,rows,hist
        rows = out
        hist.append(sum(x.bit_count() for x in rows))

def rooted_core(m, root, clique):
    L = ([0] if root else []) + [1<<i for i in range(m)] + [
        (1<<i)|(1<<j) for i,j in combinations(range(m),2)]
    def edge(a,b):
        i,j = a.bit_count(), b.bit_count()
        if not i or not j: return i+j == 1
        if i==j==1: return clique
        return not (a&b)
    A = [sum(1<<j for j,b in enumerate(L) if j!=i and edge(a,b)) for i,a in enumerate(L)]
    return L,A

def search(m,root,clique,seconds):
    start = monotonic()
    stop = start+seconds
    L,A = rooted_core(m,root,clique)
    n = len(A)
    full = (1<<n)-1
    _,base,hist = game(A,n)
    label = (m,root,clique)
    if not any(base):
        print(label,"Q itself two-cop win",hist,flush=True)
        return
    reps = {}
    for c in range(n):
        for r in bits(full & ~(A[c]|1<<c)):
            for z in bits(A[c]&A[r]):
                for v in bits(A[c]&A[r]&~(A[z]|1<<z)):
                    for u in bits(A[r]&~(A[c]|A[z]|1<<v|1<<z|1<<c)):
                        t = c,z,r,u,v
                        assert len(set(t))==5
                        # Complete invariant for the action of S_m on ordered seed tuples.
                        key = tuple(sorted(sum(((L[w]>>j)&1)<<i for i,w in enumerate(t))
                                           for j in range(m)))
                        reps.setdefault(key,t)
    if not reps:
        print(label,"no seed in Q",flush=True)
        return
    B = list(range(1,n+1))
    D = list(range(n+1,2*n+1))
    clauses = set()
    def ban(lits):
        clauses.add(tuple(sorted(lits)))
    for T,U in [(B,D),(D,B)]:
        for i in range(n):
            # One cop on the boundary and one in Q must not dominate Q.
            ban([-T[x] for x in bits(full & ~(A[i]|1<<i))])
            for j in bits(A[i]):
                for k in bits(A[j]&~(A[i]|1<<i)):
                    # Exclusive i and neutral j,k give k-j-i-boundary-s-other.
                    ban([-T[i],U[i],T[j],U[j],T[k],U[k]])
                    for h in bits(A[k]&~(A[i]|A[j]|1<<i|1<<j)):
                        # s-boundary-i-j-k-h, including all endpoint orientations.
                        ban([-T[i],T[j],T[k],T[h]])
                for k in bits(full&~(A[i]|A[j]|1<<i|1<<j)):
                    # k-boundary-s-other-i-j.
                    ban([-T[k],U[k],-U[i],T[i],T[j],U[j]])
    counts = Counter()
    with Solver(name='g3',bootstrap_with=sorted(clauses)) as sl:
        for c,z,r,u,v in reps.values():
            if monotonic()>stop: break
            fixed = [B[c],B[u],-B[r],-B[z],-B[v],D[r],-D[c],-D[z]]
            done = False
            while monotonic()<stop:
                if not sl.solve(assumptions=fixed):
                    done=True
                    break
                model = set(sl.get_model())
                X = sum(1<<i for i in range(n) if B[i] in model)
                Y = sum(1<<i for i in range(n) if D[i] in model)
                H = [a | (((X>>i)&1)<<n) | (((Y>>i)&1)<<(n+1)) for i,a in enumerate(A)]+[X,Y]
                ix,rows,h = game(H,n)
                req = [(n,c,r),(c,z,u),(n,z,v)]
                passed = [bool(rows[ix[min(a,b),max(a,b)]]>>w&1) for a,b,w in req]
                counts["finite_hosts_checked"]+=1
                if all(passed):
                    print("SURVIVOR",label,"labels",L,"B,D",X,Y,"(c,z,r,u,v)",(c,z,r,u,v),
                          "exit mask",((Y>>u)&1)+2*((Y>>v)&1)+4*((A[u]>>v)&1),
                          "round totals",h,"min row",min(x.bit_count() for x in rows),
                          "required rows",[rows[ix[min(a,b),max(a,b)]] for a,b,w in req],
                          "A for Q,b,d",H,flush=True)
                    return True
                # Adding boundary edges never helps a Q-confined robber.
                # If only particular states lose, scope the blocking clause to this tuple.
                clause=[-B[i] for i in bits(X)]+[-D[i] for i in bits(Y)]
                if any(rows):
                    clause += [-j for j in fixed]
                    counts["nonempty_fixed_point"]+=1
                sl.add_clause(clause)
            if done: counts["exhausted_tuple_orbits"]+=1
    print(label,"order Q",n,"tuple orbits",len(reps),"clauses",len(clauses),
          dict(counts),"seconds",round(monotonic()-start,1),flush=True)

for m,root,clique,sec in [(5,False,False,32),(5,True,False,48),
                          (5,False,True,18),(5,True,True,18),
                          (6,False,False,45),(6,True,False,45),
                          (7,True,False,55)]:
    if search(m,root,clique,sec):
        break
```
