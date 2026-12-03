```python
from itertools import permutations, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# The stable regime is excluded. Test the same family at n=3,...,8,
# where neither three disjoint cops nor all the path templates need exist.
P = list(permutations(range(3)))
def transpose(t):
    return sum(1 << (3*j+i) for i in range(3) for j in range(3)
               if t & (1 << (3*i+j)))
def rel(u,v):
    return sum(1 << (3*i+j) for i in range(3) for j in range(3) if u[i]==v[j])
def canon(t):
    return min(t, transpose(t))
identity = rel(P[0],P[0])
types = sorted({canon(rel((0,1,2),v)) for v in permutations(range(6),3)}
               - {identity})
idx = {t:i for i,t in enumerate(types)}
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def conjugate(t,p):
    return canon(sum(1 << (3*p[i]+p[j]) for i in range(3) for j in range(3)
                     if t & (1 << (3*i+j))))
maps = [[idx[conjugate(t,p)] for t in types] for p in P]
def image(x,f):
    return sum(1 << f[i] for i in bits(x))
print("type index -> canonical 9-bit matching:", types, flush=True)

def search(n, budget):
    V = list(permutations(range(n),3))
    N = len(V)
    U = (1<<N)-1
    R = [[-1]*N for _ in V]
    E = [[0]*N for _ in types]
    reps = {}
    for a,b in combinations(range(N),2):
        t = rel(V[a],V[b])
        if a==0:
            reps[t] = b
        h = idx[canon(t)]
        R[a][b] = R[b][a] = h
        E[h][a] |= 1<<b
        E[h][b] |= 1<<a
    seconds = list(reps.values())
    active = sum(1<<h for h in range(len(types)) if E[h][0])
    free = active & ~1
    stats = Counter()
    residual = []
    residual_size = 0
    aux = {}
    start = monotonic()
    with Solver(name='g4') as s:
        s.add_clause([1])
        for h in range(1,len(types)):
            s.add_clause([h+1,-h-1] if free & (1<<h) else [-h-1])

        def require_safe(C):
            # For these three starting cops, some r must avoid all three
            # closed neighborhoods. Encode the full necessary condition
            # rather than blocking just the present mask.
            terms = set()
            for r in range(N):
                if r in C:
                    continue
                q = sum(1<<i for i in {R[c][r] for c in C})
                if not q & 1:
                    terms.add(q)
            minimal = [q for q in terms if not any(z!=q and z&q==z for z in terms)]
            for f in maps:
                clause = []
                for q in minimal:
                    z = image(q,f)
                    if z not in aux:
                        y = len(types)+len(aux)+1
                        aux[z] = y
                        for h in bits(z):
                            s.add_clause([-y,-h-1])
                    clause.append(aux[z])
                s.add_clause(clause)

        while monotonic()-start < budget and s.solve():
            D = sum(1<<(x-1) for x in s.get_model() if 1<=x<=len(types))
            nb = [0]*N
            for h in bits(D):
                nb = [x|y for x,y in zip(nb,E[h])]
            if n<=6:
                component = frontier = 1
                while frontier:
                    vicinity = 0
                    for a in bits(frontier):
                        vicinity |= nb[a]
                    frontier = vicinity & ~component
                    component |= frontier
                if component!=U:
                    cut = sum(1<<h for h in bits(active)
                              if any(E[h][a] & ~component for a in bits(component)))
                    assert not cut&D
                    for f in maps:
                        s.add_clause([h+1 for h in bits(image(cut,f))])
                    stats["disconnect cuts"] += 1
                    continue
            closed = [v|(1<<i) for i,v in enumerate(nb)]
            C = None
            for b in [0]+seconds:
                missing = U & ~(closed[0]|closed[b])
                c = next((i for i,v in enumerate(closed) if not missing&~v),None)
                if c is not None:
                    C = (0,b,c)
                    break
            if C is not None:
                require_safe(C)
                stats["domination cuts"] += 1
                continue

            def extend(path, available):
                if len(path)==6:
                    return path
                last = path[-1]
                rest = available & ~nb[last]
                for z in bits(available & nb[last]):
                    ans = extend(path+(z,),rest & ~(1<<z))
                    if ans is not None:
                        return ans
            path = None
            for b in seconds:
                if nb[0] & (1<<b):
                    path = extend((0,b),U & ~(closed[0] | (1<<b)))
                    if path is not None:
                        break
            if path is not None:
                pos = neg = 0
                for a,b in combinations(range(6),2):
                    q = 1<<R[path[a]][path[b]]
                    if b==a+1:
                        pos |= q
                    else:
                        neg |= q
                assert not pos&~D and not neg&D
                for f in maps:
                    s.add_clause([-h-1 for h in bits(image(pos&~1,f))] +
                                 [h+1 for h in bits(image(neg,f))])
                stats["path cuts"] += 1
                continue

            # Connected, P6-free, and no dominating triple. Only these
            # residual masks could actually need a three-cop fixed point.
            orbit = {image(D,f) for f in maps}
            residual_size += len(orbit)
            residual.append(min(orbit))
            for d in orbit:
                s.add_clause([-h-1 if d & (1<<h) else h+1 for h in bits(free)])
        complete = not s.solve()
    print("n",n,"active masks",1<<free.bit_count(),"complete",complete,
          "cuts",dict(stats),"residual masks",residual_size,"orbits",len(residual),
          "first reps(hex)",[hex(d) for d in residual[:24]],
          "seconds",round(monotonic()-start,2),flush=True)

for n in range(3,9):
    search(n,38)
```
