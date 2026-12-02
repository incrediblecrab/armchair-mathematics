```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache

# At m=k, cutting the first root edge leaves two perfect b-ary trees
# A and B of height h. B contains the original root. Keep that edge
# distinguished so that the exact symmetry controls are easy to check.
children, index, size, incoming_degree = [], {}, [], []
def node(groups=()):
    counts = Counter()
    for t, c in groups:
        if c:
            assert c > 0
            counts[t] += c
    key = tuple(sorted(counts.items()))
    if key not in index:
        t = index[key] = len(children)
        children.append(key)
        size.append(1 + sum(c*size[s] for s,c in key))
        incoming_degree.append(max([1 + sum(counts.values())] +
                                   [incoming_degree[s] for s in counts]))
    return index[key]

leaf = node()
def star(c):
    return node([(leaf,c)])
def join(halves):
    a,b = halves
    return node((*children[b], (a,1)))

# Independent certificate from the distance matrix: x>0 implies
# min_i (Dx)_i/x_i <= rho <= max_i (Dx)_i/x_i.
# Equal child subtrees of each representative form one child orbit.
@cache
def bounds(root, extra=13):
    p, multiplicity, population, depth, typ = [-1], [1], [1], [0], [root]
    for i,t in enumerate(typ):
        for s,c in children[t]:
            typ.append(s)
            p.append(i)
            multiplicity.append(c)
            population.append(population[i]*c)
            depth.append(depth[i]+1)
    n = sum(population)
    assert n == size[root]
    weights = [c*d for c,d in zip(population,depth)]
    N = len(p)
    x = [1]*N
    tolerance_den = n << extra
    keep = 4*n.bit_length() + extra + 48
    for step in range(1200):
        mass = x.copy()
        for i in range(N-1,0,-1):
            mass[p[i]] += multiplicity[i]*mass[i]
        total = mass[0]
        y = [0]*N
        y[0] = sum(w*v for w,v in zip(weights,x))
        for i in range(1,N):
            y[i] = y[p[i]] + total - 2*mass[i]
        if step % 4 == 3:
            l = r = 0
            for i in range(1,N):
                if y[i]*x[l] < y[l]*x[i]:
                    l = i
                if y[i]*x[r] > y[r]*x[i]:
                    r = i
            if (y[r]*x[l]-y[l]*x[r])*tolerance_den < x[l]*x[r]:
                return Q(y[l],x[l]), Q(y[r],x[r])
        # Only the trial vector is rounded; Dx and both bounds are exact.
        shift = max(0, max(y).bit_length()-keep)
        x = [max(1,v >> shift) for v in y] if shift else y
    raise ArithmeticError(("bounds did not converge", n, extra))

def family(b,h):
    @cache
    def perfect(d):
        return leaf if d == 0 else node([(perfect(d-1),b)])
    def edit(d, replacements):
        if not replacements:
            return perfect(d)
        if () in replacements:
            assert len(replacements) == 1
            return replacements[()]
        buckets = defaultdict(dict)
        for path,v in replacements.items():
            buckets[path[0]][path[1:]] = v
        return node([(perfect(d-1),b-len(buckets))] +
                    [(edit(d-1,dct),1) for dct in buckets.values()])
    def E(repl):
        return edit(h,repl)
    u = perfect(h)
    last = (b-1,)*(h-1)
    prev = last[:-1]+(b-2,)
    first = (0,)*h
    nxt = first[:-1]+(1,)
    hole = E({last:leaf})
    short = star(b-1)
    twig = star(1)

    ca = (E({last:twig}),u)
    alts = []
    for j in range(h-1):
        site = (b-1,)*j + (0,)*(h-j)
        alts.append((("A",site), (E({last:leaf,site:twig}),u)))
    yield -1,"add",("A",last),ca,alts
    yield -1,"del",("A",prev+(b-1,)),(E({last:leaf,prev:short}),u),[
        (("B",last+(b-1,)),(hole,E({last:short})))]

    a = E({first:twig})
    d = E({last:short})
    yield 0,"add",("B",first),(u,a),[(("A",first),(a,u))]
    yield 0,"del",("A",last+(b-1,)),(d,u),[(("B",last+(b-1,)),(u,d))]

    bump = star(b)
    double = node([(leaf,b-1),(twig,1)])
    plus = E({first:bump})
    yield 1,"add",("B",nxt),(u,E({first:bump,nxt:twig})),[
        (("A",first),(E({first:twig}),plus)),
        (("B",first+(0,)),(u,E({first:double})))]
    yield 1,"del",("B",first+(b-1,)),(u,E({first:short})),[
        (("B",last+(b-1,)),(u,E({first:bump,last:short})))]

def lg(q):
    e = q.numerator.bit_length()-q.denominator.bit_length()
    return e - (q < Q(2)**e)

def simple_between(l,r):
    for q in range(1,100000):
        z = Q((l*q).__floor__()+1,q)
        if z < r:
            return z
    return (l+r)/2

def dense_check(z):
    # Delta=3,h=2,m=3: A is rooted at 1, B at 0.
    # C extends vertex 7; T extends vertex 10.
    import sympy as sp
    from collections import deque
    edges = [(0,i) for i in (1,2,3)] + [
        (1,4),(1,5),(2,6),(2,7),(3,8),(3,9),
        (4,10),(4,11),(5,12),(5,13),(6,14),(6,15)]
    dets = []
    for site in (7,10):
        adj = [[] for _ in range(17)]
        for a,b in edges+[(site,16)]:
            adj[a].append(b)
            adj[b].append(a)
        rows = []
        for i in range(17):
            ds = [-1]*17
            ds[i] = 0
            todo = deque([i])
            while todo:
                a = todo.popleft()
                for b in adj[a]:
                    if ds[b] < 0:
                        ds[b] = ds[a]+1
                        todo.append(b)
            rows.append(ds)
        dets.append((z.numerator*sp.eye(17)-z.denominator*sp.Matrix(rows)).det(method="domain-ge"))
    assert dets[0] > 0 > dets[1]
    print("BFS distance-matrix certificate: z, det(pI-qD_C), det(pI-qD_T):",z,*dets)

grid = [(2,h) for h in (2,8,16,32,64)] + [(4,16),(16,16),(256,8),(65536,3),(10**6,2)]
totals = Counter()
maxn = 0
print("Gap columns: m=k-1 add/del, then m=k+1 add/del.")
print("Each [a,b] certifies 2^a <= min_site(rho(T)-rho(C)) <= 2^b.")
for b,h in grid:
    gaps = []
    for off,op,siteC,C,alts in family(b,h):
        c = join(C)
        n = size[c]
        assert n == 2*(b**(h+1)-1)//(b-1) + off*b + (1 if op=="add" else -1)
        maxn = max(n,maxn)
        lows, highs = [], []
        for siteT,T in alts:
            t = join(T)
            for s in (c,t):
                assert size[s] == n
                assert max([sum(v for _,v in children[s])] +
                           [incoming_degree[u] for u,_ in children[s]]) == b+1
            if off == 0:
                assert sorted(C) == sorted(T)
                totals["isomorphic",op] += 1
                continue
            for precision in (13,40,100,240):
                lc,hc = bounds(c,precision)
                lt,ht = bounds(t,precision)
                if ht < lc:
                    print("COUNTEREXAMPLE b,h,m,op,C-site,T-site,n,z:",
                          b,h,b**(h-1)+off,op,siteC,siteT,n,(ht+lc)/2,flush=True)
                    raise SystemExit
                if hc < lt:
                    break
            else:
                raise ArithmeticError(("unresolved",b,h,off,op,siteT))
            totals["C<T",op] += 1
            lows.append(lt-hc)
            highs.append(ht-lc)
            if (b,h,off,op,siteT) == (2,2,1,"add",("A",(0,0))):
                dense_check(simple_between(hc,lt))
        if lows:
            gaps.append((lg(min(lows)),lg(min(highs))+1))
    print("b,h",b,h,"gap exponents",gaps,flush=True)
print("Exact comparisons:",dict(totals),"maximum order:",maxn)
```
