```python
from functools import cache
from itertools import product
import networkx as nx

P = 998244353
def rooted(g, r, parent=None):
    return tuple(sorted(rooted(g, v, r) for v in g[r] if v != parent))

limbs = []
for s in (3, 4, 5, 6):
    g = nx.disjoint_union(nx.path_graph(s), nx.path_graph(s))
    g.add_edge(0, s+1)
    limbs.append((rooted(g, 0), rooted(g, s+1)))

def mul(a, b):
    c = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return [x % P for x in c]

def spectrum(q):
    p = [0] + [pow(1-pow(q, j, P), -1, P) for j in range(1, 298)]
    def parent(children, cut_weight):
        # Store S and B(z)/z. A retained edge contributes -B(z);
        # an omitted edge contributes cut_weight*S.
        a = [1]
        for s, b in children:
            a = mul(a, [cut_weight*s % P] + [(-x) % P for x in b])
        return sum(x*y for x,y in zip(a,p[1:])) % P, a

    def diff(t):
        @cache
        def limb(u):
            return parent([limb(v) for v in u], t)
        choices = [(limb(a),limb(b)) for a,b in limbs]
        assert all(a[0] == b[0] for a,b in choices)
        sides = [[],[]]
        for w in product((0,1), repeat=4):
            sides[sum(w)%2].append(parent([ab[i] for ab,i in zip(choices,w)], 1))
        return (parent(sides[0],1)[0] - parent(sides[1],1)[0]) % P

    # There are 256 marked edges: 8 bins times sum_s (2s-1).
    # Invert the evaluation on all 512th roots of unity; no degree aliasing.
    N = 512
    omega = pow(3, (P-1)//N, P)
    assert pow(omega,N//2,P) == P-1
    samples = [diff(pow(omega,j,P)) for j in range(N)]
    invN = pow(N,-1,P)
    coeff = []
    for k in range(N):
        step = pow(omega,-k,P)
        a = 0
        for v in reversed(samples):
            a = (a*step+v) % P
        coeff.append(a*invN % P)
    assert not any(coeff[257:])
    assert sum(coeff) % P == samples[0] == {3:540478675,243:361411478}[q]
    support = [i for i,v in enumerate(coeff) if v]
    print("q",q,"first 12 even-minus-odd internal-cut layers",coeff[:12],
          "nonzero layers",len(support),"first",min(support),"last",max(support),
          "sum of layers above 8",sum(coeff[9:])%P,flush=True)

for q in (3,243):
    spectrum(q)
```
