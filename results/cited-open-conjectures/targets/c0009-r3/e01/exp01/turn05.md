```python
from itertools import combinations
from math import comb
from time import monotonic
from pysat.solvers import Solver

def run():
    n, a = 24, 8
    V = range(n)
    pairs = list(combinations(V, 2))
    B = {e: k for k, e in enumerate(pairs, 2)}
    top = 1 + len(pairs)
    cnf = [[1]]

    def fresh():
        nonlocal top
        top += 1
        return top

    def add(*xs):
        if 1 not in xs:
            cnf.append([x for x in xs if x != -1])

    # Exact unary counts, truncated at cap. Index 0 is constant true.
    def unary(xs, cap):
        if len(xs) == 1:
            return [1, xs[0]]
        m = len(xs) // 2
        L, R = unary(xs[:m], cap), unary(xs[m:], cap)
        O = [1] + [fresh() for _ in range(min(cap, len(xs)))]
        for i, x in enumerate(L):
            for j, y in enumerate(R):
                t = i+j
                if 0 < t < len(O):
                    add(-x, -y, O[t])
                if t+1 < len(O):
                    add(L[i+1] if i+1 < len(L) else -1,
                        R[j+1] if j+1 < len(R) else -1, -O[t+1])
        return O

    def blue(i,j):
        return B[min(i,j),max(i,j)]

    # A common blue neighbor of i,j can occur on only one of the two
    # open cyclic arcs: one on each arc would be a blue perimeter.
    # Orient i->j if the clockwise open arc from i to j is empty of
    # common blue neighbors. Ties are arbitrary.
    D = {e: fresh() for e in pairs}
    arrow = {}
    for i,j in pairs:
        for x,y,d in ((i,j,D[i,j]),(j,i,-D[i,j])):
            z = arrow[x,y] = fresh()
            add(-z, B[i,j])
            add(-z, d)
            add(-B[i,j], -d, z)
    for i,j,k in combinations(V,3):
        add(-B[i,j],-B[j,k],-D[i,k])
        add(-B[i,k],-B[j,k], D[i,j])
        add(-B[i,j],-B[i,k], D[j,k])
        # Every blue triangle is oriented cyclically. Both the in- and
        # the out-neighbors of any vertex therefore form red cliques.
        for v,x,y in ((i,j,k),(j,i,k),(k,i,j)):
            add(-arrow[v,x],-arrow[v,y],-blue(x,y))
            add(-arrow[x,v],-arrow[y,v],-blue(x,y))
    for i,j,k,l in combinations(V,4):
        add(-B[i,j],-B[j,k],-B[k,l],-B[i,l])

    # Independent of the seed: bound the final number of red edges.
    # When [i,j] grows, the two endpoint-start lengths have previous
    # values p on [i,j-1] and q on [i+1,j]. A red ij increases them
    # in total by max(0,q+1-p)+max(0,p+1-q) >= 2. Telescoping
    # over all intervals bounds twice the red edge count.
    maxred = sum(min(a-2,k) for k in V)
    minblue = comb(n,2)-maxred
    maxblue = n*(a-1)  # each outgoing clique has at most a-1 vertices
    print("Necessary for any repair: red <=", maxred,
          "; blue in", (minblue,maxblue), "; max blue degree", 2*(a-1),
          flush=True)

    deficits = []
    for v in V:
        for out in (True,False):
            xs = [arrow[v,w] if out else arrow[w,v] for w in V if w != v]
            count = unary(xs,a)
            add(-count[a])
            if out:
                deficits.extend(-count[k] for k in range(1,a))
    # Sum_v (7 - blue outdegree(v)) = 168 - number of blue edges.
    gap = maxblue-minblue
    missing = unary(deficits,gap+1)
    add(-missing[gap+1])

    states = {}
    def start(i,j,t,d):
        if t == 1:
            return 1
        if t == a or j-i+1 < t:
            return -1
        return states[i,j,t,d]

    for width in range(2,n+1):
        for i in range(n-width+1):
            j = i+width-1
            for t in range(2,min(a,width)+1):
                for d in (0,1):
                    y = -1 if t == a else fresh()
                    states[i,j,t,d] = y
                    skip = start(i+d,j-1+d,t,d)
                    sub = start(i+1-d,j-d,t-1,1-d)
                    add(-skip,y)
                    add(B[i,j],-sub,y)
                    add(-y,skip,-B[i,j])
                    add(-y,skip,sub)
                    add(-y,start(i,j,t-1,d))

    eq = 1
    for j in range(1,n-1):
        x,y = B[0,j],B[n-1-j,n-1]
        add(-eq,-x,y)
        z = fresh()
        add(-eq,-x,-y,z)
        add(-eq,x,y,z)
        eq = z

    print("Seed-independent repair obstruction:", top, "variables,",
          len(cnf), "clauses", flush=True)
    with Solver(name="cadical195", bootstrap_with=cnf) as s:
        def search(assumptions, seconds):
            deadline = monotonic()+seconds
            result = None
            while result is None and monotonic() < deadline:
                s.conf_budget(3000)
                result = s.solve_limited(assumptions=assumptions)
            return result

        result = search([],150)
        print("All final blue counts:", result, flush=True)
        if result is False:
            return
        if result is None:
            # Nested subfamilies. Each UNSAT tightens a necessary bound
            # on how many blue edges can remain after a successful repair.
            until = monotonic()+119
            for k in range(gap):
                remaining = until-monotonic()
                if remaining < 1:
                    break
                result = search([-missing[k+1]],remaining)
                print(f"Final blue count >= {maxblue-k}: {result}", flush=True)
                if result is not False:
                    break
        if result is not True:
            return
        model = set(s.get_model())
        colors = {e for e in pairs if B[e] in model}

    cycles = sum(all(e in colors for e in ((i,j),(j,k),(k,l),(i,l)))
                 for i,j,k,l in combinations(V,4))
    red = [0,0]
    for v in combinations(V,a):
        for d,w in enumerate((v,v[::-1])):
            p = (w[0],w[7],w[1],w[6],w[2],w[5],w[3],w[4])
            red[d] += all(tuple(sorted(e)) not in colors for e in zip(p,p[1:]))
    print("Blue edges (all others red):", sorted(colors))
    print("Counts: red identity, red reflection, blue perimeter:", *red, cycles)
    assert (*red,cycles) == (0,0,0)

run()
```
