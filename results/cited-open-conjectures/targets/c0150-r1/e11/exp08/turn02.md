```python
from functools import cache
from itertools import product
from collections import Counter
import networkx as nx

def rooted(g, r, parent=None):
    return tuple(sorted(rooted(g, v, r) for v in g[r] if v != parent))

def matchings(ids):
    if not ids:
        yield ()
    else:
        for j in range(1, len(ids)):
            for rest in matchings(ids[1:j] + ids[j+1:]):
                yield ((ids[0], ids[j]),) + rest

def parity(pair):
    sides = [[], []]
    for w in product((0,1), repeat=4):
        sides[sum(w) % 2].append(tuple(sorted(p[b] for p,b in zip(pair,w))))
    return tuple(tuple(sorted(side)) for side in sides)

types = sorted({rooted(g,r) for g in nx.nonisomorphic_trees(5) for r in g})
cases = [(m, parity([(types[i], types[j]) for i,j in m]))
         for omit in range(9)
         for m in matchings(tuple(i for i in range(9) if i != omit))]
reroot = []
for s in (3,4,5,6):
    g = nx.disjoint_union(nx.path_graph(s), nx.path_graph(s))
    g.add_edge(0,s+1)
    reroot.append((rooted(g,0), rooted(g,s+1)))
cut = parity(reroot)

def shell_solver(n, k):
    # A vertex of color c>8 can be recolored to some color <=8,
    # saving at least c-8. Thus colors 0,...,8+k suffice through min+k.
    cap = 8+k
    # Nonnegative coefficient packing. Every conditional minimum is <=n+cap
    # by a bipartite coloring away from the root. At weight w<=n+cap+k,
    # the number of assignments is <= binom(n+w-1,w) < 2**width.
    width = 2*n + cap + k + 1
    mask = (1 << (width*(k+1))) - 1
    digit = (1 << width) - 1

    def rows(t):
        factors = [allowed(u) for u in t]
        out = []
        for c in range(cap+1):
            shift, h = c, 1
            for f in factors:
                a, b = f[c]
                shift += a
                h = h*b & mask
            out.append((shift,h))
        return out

    def add(terms, base):
        return sum(b << (width*(a-base)) for a,b in terms if base <= a <= base+k) & mask

    @cache
    def allowed(t):
        r = rows(t)
        shifts = [a for a,_ in r]
        base = min(shifts)
        total = add(r, base)
        uniq = shifts.count(base) == 1
        result = []
        for i,(a,b) in enumerate(r):
            if uniq and a == base:
                rest = r[:i] + r[i+1:]
                new = min(x for x,_ in rest)
                result.append((new,add(rest,new)))
            else:
                subtract = b << (width*(a-base)) if a <= base+k else 0
                result.append((base,(total-subtract) & mask))
        return result

    def series(t):
        r = rows(t)
        base = min(a for a,_ in r)
        total = add(r,base)
        return base, tuple((total >> (width*i)) & digit for i in range(k+1))
    return series

def compare(solve, trees, k):
    (a,e),(b,o) = map(solve,trees)
    m = min(a,b)
    for w in range(m,m+k+1):
        x = e[w-a] if w >= a else 0
        y = o[w-b] if w >= b else 0
        if x != y:
            return m,w,x,y
    return m,None,None,None

todo = cases
hist = Counter()
best = None
abs_weights = []
for k in (6,12,24):
    solve = shell_solver(169,k)
    remaining = []
    for m,ts in todo:
        base,w,x,y = compare(solve,ts,k)
        if w is None:
            remaining.append((m,ts))
        else:
            hist[w-base] += 1
            abs_weights.append(w)
            if best is None or (w-base,w) > best[:2]:
                best = (w-base,w,m,base,x,y)
    print("order 169: excess searched",k,"remaining",len(remaining),flush=True)
    todo = remaining
    if not todo:
        break
print("169 first-difference excess histogram", sorted(hist.items()))
if best:
    print("169 absolute first-weight range",min(abs_weights),max(abs_weights))
    print("169 longest delay (excess,weight,matching,minimum,even count,odd count)",best)
    print("root types indexed from zero", types)
for k in (8,16,32):
    ans = compare(shell_solver(297,k),cut,k)
    print("297 excess searched",k,"(minimum, first difference, even count, odd count)",ans,flush=True)
    if ans[1] is not None:
        break
```
