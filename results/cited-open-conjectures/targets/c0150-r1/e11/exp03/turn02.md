```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from operator import mul
import networkx as nx

P = 998244353
def dot(a, b):
    return sum(map(mul, a, b)) % P

def evaluator(q):
    p = (0,) + tuple(pow(1-pow(q, j, P), -1, P) for j in range(1, 41))
    @cache
    def factor(tree):
        f = forest(tree)
        return (dot(f, p[1:]),) + tuple(-x % P for x in f)
    def forest(pieces):
        f = [1]
        for piece in pieces:
            g = factor(piece)
            h = [0] * (len(f)+len(g)-1)
            for i, x in enumerate(f):
                for j, y in enumerate(g):
                    h[i+j] += x*y
            f = [x % P for x in h]
        return tuple(f)
    return p, forest

def sites(H):
    @cache
    def code(v, par):
        return tuple(sorted(code(w, v) for w in H[v] if w != par))
    ans = {code(v, None): v for v in H}
    code.cache_clear()
    return ans

@cache
def freecode(tree):
    H = nx.Graph()
    def add(a, parent):
        v = len(H)
        H.add_node(v)
        if parent is not None:
            H.add_edge(parent, v)
        for b in a:
            add(b, v)
    add(tree, None)
    return min(sites(H))

p, forest = evaluator(3)
p2, forest2 = evaluator(243)
def moments(diff, t, weights):
    return tuple(dot(diff, weights[j+1:]) for j in range(t+1))

# A forest of t rooted pieces corresponds bijectively to a rooted tree on
# t+1 vertices: delete its root. This includes every possible graft bundle.
inventory = {}
for t in range(7, 12):
    codes = sorted(a for H in nx.nonisomorphic_trees(t+1) for a in sites(H))
    assert len(codes) == len(set(codes))
    inventory[t] = [(a, forest(a)) for a in codes]
print("forest counts:", {t:len(v) for t,v in inventory.items()}, flush=True)

for m, ts in [(12, (10,)), (14, (8,9,10,11)), (15, (7,8,9))]:
    paircounts = Counter()
    checks, iso, second, unresolved = Counter(), Counter(), Counter(), Counter()
    prod3, prod243 = defaultdict(lambda:1), defaultdict(lambda:1)
    examples = []
    for h, H in enumerate(nx.nonisomorphic_trees(m)):
        reps = sites(H)
        B = {a:forest(a) for a in reps}  # coefficient list starting at z^1
        for t in ts:
            groups = defaultdict(list)
            for a, coeff in B.items():
                # Necessary for gap >= t, since the top t coefficients agree.
                groups[coeff[-t:]].append(a)
            for group in groups.values():
                for a,b in combinations(group,2):
                    paircounts[t] += 1
                    w = moments(tuple((x-y)%P for x,y in zip(B[a],B[b])),t,p)
                    w2 = None
                    for graft, g in inventory[t]:
                        val = dot(w,g)
                        checks[t] += 1
                        if val:
                            prod3[t] = prod3[t]*val % P
                            continue
                        left = tuple(sorted(a+graft))
                        right = tuple(sorted(b+graft))
                        if freecode(left) == freecode(right):
                            iso[t] += 1
                            continue
                        if w2 is None:
                            w2 = moments(tuple((x-y)%P for x,y in
                                               zip(forest2(a),forest2(b))),t,p2)
                        val2 = dot(w2,forest2(graft))
                        if val2:
                            second[t] += 1
                            prod243[t] = prod243[t]*val2 % P
                        else:
                            unresolved[t] += 1
                            if len(examples)<10:
                                examples.append((h,sorted(H.edges()),reps[a],reps[b],graft))
    print("m =",m,"rows (t, site pairs, forests tested, isomorphic, separated only at 243,"
          " unresolved, product of nonzero squared differences at 3 and at 243):",
          [(t,paircounts[t],checks[t],iso[t],second[t],unresolved[t],
            prod3[t]**2%P,prod243[t]**2%P) for t in ts],
          "survivors:",examples,flush=True)
```
