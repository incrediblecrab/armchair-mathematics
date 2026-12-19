```python
from itertools import combinations
from functools import cmp_to_key, cache
from time import monotonic
from pysat.solvers import Solver

def blue(a, b):
    return (a-b) % 8 not in (3, 4, 5)

def search(t, seconds):
    start = monotonic()
    q = 2*t+1
    w = [a for a in range(8) for _ in range(1 if a in (2,5,7) else t)]
    n = len(w)
    ids = [[i for i in range(n) if w[i] == a] for a in range(8)]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    with Solver(name='cadical195') as sat:
        sat.add_clause([1])
        def add(*xs):
            if 1 not in xs:
                sat.add_clause([x for x in xs if x != -1])
        lt = [[-1]*n for _ in w]
        for x,y in combinations(range(n),2):
            u = 1 if w[x] == w[y] else var()
            lt[x][y],lt[y][x] = u,-u
        for x,y,z in combinations(range(n),3):
            add(-lt[x][y],-lt[y][z],lt[x][z])
            add(lt[x][y],lt[y][z],-lt[x][z])
        add(lt[ids[5][0]][ids[7][0]])

        def ge(A,k):
            return 1 if k <= 0 else A[k-1] if k <= len(A) else -1
        def merge(A,B):
            C = [var() for _ in range(len(A)+len(B))]
            for i in range(len(A)+1):
                for j in range(len(B)+1):
                    if i+j:
                        add(-ge(A,i),-ge(B,j),ge(C,i+j))
                    if i+j < len(C):
                        add(ge(A,i+1),ge(B,j+1),-ge(C,i+j+1))
            return C

        # A directed blue edge stores thresholds for the number of completed
        # low/high pairs in a left-start prefix ending with that edge.
        H = {}
        for x in range(n):
            for y in range(n):
                if x != y and blue(w[x],w[y]):
                    A = H[x,y] = [var() for h in range(t)]
                    add(-lt[x][y],A[0])
                    for u,v in zip(A,A[1:]):
                        add(-v,u)

        for a in range(8):
            types = [(a+d)%8 for d in range(3)]
            C = {x for b in types for x in ids[b]}
            if len(C) != q: continue
            rank = []
            for v in range(n):
                groups = sorted(([lt[y][v] for y in ids[b] if y != v]
                                 for b in types),key=len)
                rank.append(merge(merge(*groups[:2]),groups[2]))
            for x in range(n):
                if x in C: continue
                choices = []
                for y in sorted(C):
                    if blue(w[x],w[y]): continue
                    u = var()
                    choices.append(u)
                    for z in (0,1):
                        guard = -lt[x][y] if z else lt[x][y]
                        for r in range(q+1):
                            add(-u,guard,ge(rank[x],r+1),ge(rank[y],q-z-r))
                            add(-u,guard,-ge(rank[x],r),-ge(rank[y],q+2-z-r))
                add(*choices)

            # For x<y let f(v) count clique vertices strictly before v.
            # A clique outside [x,y] can supply a long prefix; every clique
            # vertex strictly inside (x,y) can be appended if the last end
            # is in C. Both bounds concern this same directed-edge threshold.
            for (x,y),A in H.items():
                if lt[x][y] == -1 or (x not in C and y not in C): continue
                guard = -lt[x][y]
                D = H[y,x]
                for h in range(1,t+1):
                    if x in C:
                        # h-1 clique lows before x, h-1 clique highs after y.
                        add(guard,-ge(rank[x],h-1),
                            ge(rank[y],q-int(y in C)-(h-1)+1),A[h-1])
                    if y in C:
                        # h clique lows before x, h-1 clique highs after y.
                        add(guard,-ge(rank[x],h),
                            ge(rank[y],q-1-(h-1)+1),D[h-1])
                    for r in range(q+1):
                        # If f(x)<=r and f(y)>=r+d, the interior contains
                        # at least d-[x in C] clique vertices.
                        if y in C:
                            d = q+1-2*h+int(x in C)
                            if r+d <= q:
                                add(guard,-A[h-1],ge(rank[x],r+1),-ge(rank[y],r+d))
                        if x in C:
                            d = q-2*h+1
                            if r+d <= q:
                                add(guard,-D[h-1],ge(rank[x],r+1),-ge(rank[y],r+d))

        def extensions(x,y,z):
            # x<y<z: replace one outer endpoint with the interior vertex y.
            if (x,z) not in H: return
            guard = [-lt[x][y],-lt[y][z]]
            if 1 in guard: return
            if (z,y) in H:
                for h in range(t):
                    yield (*guard,-H[x,z][h],H[z,y][h])
            if (x,y) in H:
                for h in range(t):
                    yield (*guard,-H[z,x][h],ge(H[x,y],h+2))

        def verify(word):
            N = len(word)
            @cache
            def L(i,j):
                return max([1]+[1+R(i+1,b) for b in range(i+1,j+1)
                                   if blue(word[i],word[b])])
            @cache
            def R(i,j):
                return max([1]+[1+L(a,j-1) for a in range(i,j)
                                   if blue(word[a],word[j])])
            return max(L(i,N-1) for i in range(N))

        models = added = 0
        while monotonic()-start < seconds:
            sat.conf_budget(1800)
            res = sat.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"path implications",added,
                      "conflicts",sat.accum_stats()['conflicts'],flush=True)
                return False
            models += 1
            model = set(sat.get_model())
            order = sorted(range(n),key=cmp_to_key(
                lambda x,y: 0 if x == y else -1 if lt[x][y] in model else 1))
            before = added
            for x,y,z in combinations(order,3):
                for clause in extensions(x,y,z):
                    if not any(u in model for u in clause):
                        add(*clause)
                        added += 1
            if added == before:
                word = [w[x] for x in order]
                exact = verify(word)
                red = sum(not any(blue(word[i],word[j]) for i,j in combinations(T,2))
                          for T in combinations(range(n),3))
                assert exact == q and red == 0
                print("SURVIVOR",t,''.join(map(str,word)),"left-start maximum",
                      exact,"red triangles",red,flush=True)
                return True
        print("OPEN",t,"models",models,"path implications",added,
              "conflicts",sat.accum_stats()['conflicts'],flush=True)
        return False

for t,seconds in [(4,12),(5,50),(6,60),(7,65),(8, sixty := 60)]:
    if search(t,seconds): break
```
