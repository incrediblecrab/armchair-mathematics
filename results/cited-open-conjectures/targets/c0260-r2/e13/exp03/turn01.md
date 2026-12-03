```python
from functools import lru_cache
from itertools import combinations, permutations
from hashlib import sha256
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose3, Minisat22

def experiment(n):
    start = monotonic()
    V = range(n)
    pairs = [(i,j) for i,j in combinations(V,2) if j-i not in (1,n-1)]
    atoms = [('port',i,b) for i in V for b in (1,2,3,4,5)]
    atoms += [('chord',i,j) for i,j in pairs]
    ids = {a:k for k,a in enumerate(atoms,1)}
    def P(i,b): return ids['port',i,b]  # 1=future; 2..5=singleton past ban
    def X(i,c): return len(atoms) + 5*(i%n) + c
    def exact(x):
        return [x] + [[-a,-b] for a,b in combinations(x,2)]

    @lru_cache(None)
    def count(mask,q):
        if not mask: return 1
        bit = mask & -mask
        i = bit.bit_length()-1
        rest = mask ^ bit
        return q*count(rest,q) + sum(count(rest ^ (1<<j),q)
            for k,j in pairs if k==i and rest & (1<<j))
    full = (1<<n)-1
    print("n",n,"labeled boundaries",count(full,5)-count(full,1),
          "root fixed, before palette symmetry",count(full^1,5),flush=True)

    bc = [[P(0,2)]]
    for i in V:
        opts = [P(i,b) for b in range(1,6)]
        opts += [ids['chord',a,b] for a,b in pairs if i in (a,b)]
        bc.extend(exact(opts))
        # With ban 2 fixed at the root, name the other bans by first occurrence.
        for b in (4,5):
            bc.append([-P(i,b)] + [P(j,b-1) for j in range(i)])
    wc = []
    for i in V:
        wc.extend(exact([X(i,c) for c in range(1,6)]))
        for c in range(1,6):
            wc.append([-X(i,c),-X(i+1,c)])
            if c>1: wc.append([-X(i,c),-X(i+2,c)])
        wc.append([-P(i,1),X(i-1,1),X(i,1)])
        for c in range(2,6):
            wc.extend([[-P(i,c),-X(i-1,c)],[-P(i,c),-X(i,c)]])
    for i,j in pairs:
        for a in (i-1,i):
            for b in (j-1,j):
                for c in range(2,6):
                    wc.append([-ids['chord',i,j],-X(a,c),-X(b,c)])

    # Independent blocker checker: compute actual edge distances on the cycle
    # augmented by each possible chord, or by a two-edge path to a past color.
    E = [tuple(sorted((i,(i+1)%n))) for i in V]
    def distances(extra):
        G = nx.Graph()
        G.add_edges_from(E+extra)
        # Explicit edge indices avoid NetworkX endpoint-order conventions.
        edges = E+extra
        L = nx.Graph()
        L.add_nodes_from(range(len(edges)))
        for a,b in combinations(range(len(edges)),2):
            if set(edges[a]).intersection(edges[b]): L.add_edge(a,b)
        return dict(nx.all_pairs_shortest_path_length(L))
    D = distances([])
    basepairs = [(i,j,D[i][j]) for i,j in combinations(V,2) if D[i][j]<=2]
    near = {}
    for i,j in pairs:
        d = distances([(i,j)])
        near[i,j] = [(a,b) for a,b in combinations(V,2)
                     if d[a][b]<=2 and D[a][b]>2]
    past = {}
    for i in V:
        d = distances([(i,n),(n,n+1)])
        past[i] = [a for a in V if d[a][n+1]<=2]
    def blocker(w):
        assert all(w[i]!=w[j] or (w[i]==1 and d==2) for i,j,d in basepairs)
        inc = [{w[i-1],w[i]} for i in V]
        result = []
        for k,(t,i,j) in enumerate(atoms,1):
            if t=='chord':
                fail = bool((inc[i]&inc[j])-{1})
                independently = any(w[a]==w[b]!=1 for a,b in near[i,j])
            elif j==1:
                fail = 1 not in inc[i]
                independently = not any(w[a]==1 for a,e in enumerate(E) if i in e)
            else:
                fail = j in inc[i]
                independently = any(w[a]==j for a in past[i])
            assert fail==independently, (w,(t,i,j))
            if fail: result.append(k)
        return result

    # A RUP addition is certified only if negating it gives a unit conflict.
    def certify(cnf):
        with Glucose3(bootstrap_with=cnf,with_proof=True) as prover:
            assert not prover.solve()
            proof = prover.get_proof()
        with Minisat22() as check:
            inconsistent = False
            for clause in cnf:
                if not check.add_clause(clause,no_return=False):
                    inconsistent = True
                    break
            steps = 0
            for line in proof:
                if inconsistent: break
                if line.startswith('d'): continue  # retaining verified clauses is sound
                row = list(map(int,line.split()))
                assert row[-1]==0
                clause = row[:-1]
                assert not check.propagate(assumptions=[-x for x in clause])[0], clause
                steps += 1
                if not check.add_clause(clause,no_return=False): inconsistent = True
            assert inconsistent or not check.propagate()[0]
        return steps, len(proof)

    seen, cover, seeds = set(), [], 0
    with Minisat22(bootstrap_with=bc) as boundary, Minisat22(bootstrap_with=wc) as words:
        while boundary.solve():
            selected = sorted(k for k in boundary.get_model() if 1<=k<=len(atoms))
            if not words.solve(assumptions=selected):
                print("FAILED BOUNDARY",n,[atoms[k-1] for k in selected],
                      "word infeasibility RUP",certify(wc+[[k] for k in selected]),flush=True)
                return
            model = set(words.get_model())
            w = [next(c for c in range(1,6) if X(i,c) in model) for i in V]
            # Replacing a strong color by an available 1 only broadens coverage.
            for i in V:
                if 1 not in (w[i-1],w[(i+1)%n]): w[i]=1
            assert not set(blocker(w)).intersection(selected)
            seeds += 1
            for perm in permutations((3,4,5)):
                p = (0,1,2)+perm
                for reflect in (False,True):
                    z = tuple(p[w[(-1-i)%n if reflect else i]] for i in V)
                    if z not in seen:
                        seen.add(z)
                        cl = blocker(z)
                        cover.append(cl)
                        boundary.add_clause(cl)
            if seeds%100==0:
                print("progress",n,seeds,len(seen),round(monotonic()-start,1),flush=True)
    digest = sha256('\n'.join(''.join(map(str,w)) for w in sorted(seen)).encode()).hexdigest()
    print("uncovered UNSAT",n,"seeds",seeds,"words",len(seen),"sha256",digest,
          "seconds",round(monotonic()-start,1),flush=True)
    print("checked exhaustion",n,"RUP additions, proof lines",certify(bc+cover),
          "seconds",round(monotonic()-start,1),flush=True)

for n in (11,13):
    experiment(n)
```
