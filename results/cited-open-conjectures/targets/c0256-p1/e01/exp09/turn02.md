```python
from itertools import product
from collections import defaultdict, Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from time import monotonic

# k=1. At each even-subgroup restriction the low radix b halves.
# Label the cells by p=r+b*h in Z/(32b), using physical high digit 9h.
# A middle-bit self-loop at low carry c has defect c, hence effective
# carry 9c: every nominal cube in these labels is physically realizable.
def experiment(b):
    m, N = 32*b, 64*b
    def lifts(p):
        r, h = p%b, p//b
        x = r + 2*b*((9*h)%32)
        return (x, (x+17*b)%N)
    label = {x:p for p in range(m) for x in lifts(p)}
    assert len(label) == N
    stats = defaultdict(Counter)
    exceptions = defaultdict(list)
    cache = {}
    start = monotonic()
    for p in range(0,m,2):
        E = set(lifts(p) + lifts(2*p%m))
        pairs = [(x,y) for x in E for y in E if (x+y)%N in E]
        if any(all((z+t)%N in E for t in (0,x,y,x+y))
               for x,y in pairs for z in E):
            stats[p%b]["already cube"] += 1
            continue
        # If both cells are selected, the odd cells must avoid these edges.
        # Components modulo gcd of the shifts and b have identical labels
        # up to relabeling; solve each actual component separately.
        edges = {tuple(sorted({label[(z+t)%N] for t in (0,x,y,x+y)}))
                 for x,y in pairs for z in range(1,N,2)}
        adj = {v:set() for v in range(1,m,2)}
        for e in edges:
            for v in e:
                adj[v].update(e)
        unseen = set(adj)
        sizes = []
        while unseen:
            todo = [min(unseen)]
            comp = set(todo)
            while todo:
                for v in adj[todo.pop()]:
                    if v not in comp:
                        comp.add(v)
                        todo.append(v)
            unseen -= comp
            ids = {v:i+1 for i,v in enumerate(sorted(comp))}
            clauses = tuple(sorted(tuple(-ids[v] for v in e) for e in edges if e[0] in comp))
            n = len(comp)
            key = n,clauses
            if key not in cache:
                # A decisive sufficient condition is 5/8 in each component.
                # A SAT model above it means only that this local test is weak.
                goal = 5*n//8+1
                card = CardEnc.atleast(list(range(1,n+1)),goal,top_id=n,
                                       encoding=EncType.cardnetwrk)
                with Solver(name='g4',bootstrap_with=clauses) as s:
                    s.append_formula(card.clauses)
                    s.conf_budget(18000)
                    ok = s.solve_limited()
                cache[key] = "unknown" if ok is None else ("above" if ok else "bounded")
            sizes.append((n,cache[key]))
        kind = ("bounded" if all(k=="bounded" for n,k in sizes)
                else "above" if all(k=="above" for n,k in sizes) else "mixed/unknown")
        stats[p%b][kind] += 1
        if kind != "bounded":
            exceptions[p%b].append((p,tuple(sorted(Counter(sizes).items()))))
        if monotonic()-start > 60:
            print("partial up to p =",p,flush=True)
            break
    print("b =",b,"results by p mod b:",dict(stats),flush=True)
    for r,ex in exceptions.items():
        print("  unresolved p for r =",r,":",[p for p,_ in ex],
              "first component profile:",ex[0][1],flush=True)

for b in (2,4,8):
    experiment(b)
```
