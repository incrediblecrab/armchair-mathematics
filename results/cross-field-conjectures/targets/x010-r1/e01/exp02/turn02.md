```python
from fractions import Fraction as F
from itertools import product, combinations

# Use the moment witness itself. Couple the normal forces on the two
# contact lines, then solve the remaining tangential balances along each line.
types = list(product((F(1), F(5,4)), (F(1), F(2))))
def side_law(L, R):
    z = F(3,4)
    w = (1-L*z)/(L*(R-z))
    q = {}
    for y, h in ((z, 1-w), (R, w)):
        q[-L] = q.get(-L, 0) + h*y/(L+y)
        q[y] = h*L/(L+y)
    return {t: v/2 for t, v in q.items() if v}

def build(plus, minus):
    p = {(s,t): v for s,T in ((1,plus),(-1,minus))
         for t,v in side_law(*T).items()}
    assert sum(p.values()) == 1
    # Site (s,t) denotes s*(n+t*m). Each cross-line edge changes
    # the outward normal coordinate by 2.
    g = {i: v*(23+12*i[1])/14 for i,v in p.items()}
    J = {}
    left = sorted(i for i in p if i[0] == 1)
    right = sorted((i for i in p if i[0] == -1), reverse=True)
    for i in left:
        for j in right:
            w = min(g[i], g[j])
            if w:
                J[i,j] = w
                g[i] -= w
                g[j] -= w
    assert not any(g.values())
    f = {i: v*(12+16*i[1])/7 for i,v in p.items()}
    for (i,j),w in J.items():
        f[i] -= w*(i[1]+j[1])
        f[j] -= w*(i[1]+j[1])
    cuts = []
    for line in (left, right[::-1]):
        cut = 0
        for i,j in zip(line,line[1:]):
            cut -= f[i]
            cuts.append(cut)
            if cut < 0:
                return None, min(cuts)
            if cut:
                J[i,j] = cut/(j[1]-i[1])
        assert cut == f[line[-1]]
    X = {(s,t): (s*(3-4*t)/5, s*(4+3*t)/5) for s,t in p}
    for k,target in enumerate((F(1), F(32,7))):
        assert sum(p[i]*X[i][k]**2 for i in p) == 1
        force = dict.fromkeys(p,F(0))
        for (i,j),w in J.items():
            assert w > 0
            load = w*(X[i][k]-X[j][k])
            force[i] += load
            force[j] -= load
        assert all(force[i] == p[i]*target*X[i][k] for i in p)
    return (p,J),min(cuts)

mincuts = []
for plus in types:
    row = []
    for minus in types:
        sol, low = build(plus,minus)
        row.append(str(low))
        if sol is not None:
            mincuts.append(low)
    print("plus",tuple(map(str,plus)),"minimum prefix tension by minus type:",row)
print("exact primal certificates:",len(mincuts),"of 16; overall minimum:",min(mincuts,default=None))
sol,low = build(types[-1],types[-1])
if sol is not None:
    p,J = sol
    print("Fully enlarged example, (sign,tau): mass")
    for i,v in p.items():
        print(str(i[0]),str(i[1]),str(v))
    print("Nonzero edges (sign,tau) -- (sign,tau): J")
    for (i,j),w in J.items():
        print(*(str(x) for x in (*i,*j,w)))
```
