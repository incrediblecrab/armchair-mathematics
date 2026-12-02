```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

# In the chain expansion of the incidence inverse, each petal moves up
# empty < point < line < full. The largest degree of a local chain count
# is 3: q(q+1) choices of point, then q choices of a nonport line.
# Thus every gamma coefficient has degree <= 3 in each individual order.
# Four samples per coordinate recover it exactly, without assuming symmetry.
shape = (64, 5, 5, 5)
states = list(product(range(64), range(5), range(5), range(5)))
r = (0, 1, 2, 2, 3)
port = (0, 0, 1, 0, 1)
up = ((1,), (2,3), (4,), (4,), ())
def levels(toggle):
    ls = ["123","456","157","247","168","348","269","359"] + ["789"]*toggle
    triples = {sum(1 << (int(c)-1) for c in l) for l in ls}
    core = [min(3,i.bit_count()) - (i in triples) for i in range(512)]
    rank = {}
    for c,a,b,d in states:
        p = port[a] + 2*port[b] + 4*port[d]
        rank[c,a,b,d] = r[a]+r[b]+r[d]+core[c|(p<<6)]-p.bit_count()
    lev = [[] for _ in range(10)]
    for idx, (c,*us) in enumerate(states):
        u = tuple(us)
        h = rank[(c,)+u]
        if any(rank[(c|(1<<i),)+u] == h for i in range(6) if not c & (1<<i)):
            continue
        if any(rank[(c,)+u[:i]+(v,)+u[i+1:]] == h
               for i in range(3) for v in up[u[i]]):
            continue
        lev[h].append(idx)
    return [np.array(ids, dtype=np.intp) for ids in lev]

def gamma(lev, qs):
    P = np.zeros((8000,10),dtype=object)
    for k,ids in enumerate(lev):
        P[ids,9-k] = (-1)**(9-k)
    for j in range(9,0,-1):
        w = max(1,9-j)
        Z = np.zeros((8000,w),dtype=object)
        ids = lev[j]
        assert not np.any(P[ids,w:])
        Z[ids] = P[ids,:w]
        for i in range(6):
            v = Z.reshape(32 >> i,2,1 << i,125,w)
            v[:,0] += v[:,1]
        z = Z.reshape(shape+(w,))
        for i,q in enumerate(qs,1):
            v = np.moveaxis(z,i,0)
            v[0] += q*(q+1)*v[1] + (q+1)*v[2] + q*q*v[3] + v[4]
            v[1] += v[2] + q*v[3] + v[4]
            v[2] += v[4]
            v[3] += v[4]
        for k in range(j):
            ids = lev[k]
            d = j-k
            t = Z[ids] if d%2 else -Z[ids]
            for i in range(d+1):
                P[ids,i:i+w] += t
    h = list(map(int,P[0,:9]))
    assert P[0,9] == 0 and h == h[::-1]
    g = []
    for j in range(5):
        g.append(h[j] - sum(g[i]*comb(8-2*i,j-i) for i in range(j)))
    return g

indices = list(product(range(4),repeat=3))
coeffs = {}
for toggle in (0,1):
    lev = levels(toggle)
    data = np.empty((4,4,4,5), dtype=object)
    for abc in indices:
        data[abc] = gamma(lev, tuple(2+i for i in abc))
    assert tuple(data[0,1,2]) == (
        (247896,30864978,338992629,568612018,82609500),
        (239256,29861220,328574847,552081125,80331360))[toggle]
    for axis in range(3):
        v = np.moveaxis(data,axis,0)
        orig = v.copy()
        for j in range(4):
            v[j] = sum((-1)**(j-i)*comb(j,i)*orig[i] for i in range(j+1))
    for abc in indices:
        coeffs[toggle,abc] = tuple(data[abc])
    qs = (7,8,9)
    from math import prod
    assert gamma(lev,qs) == [
        sum(coeffs[toggle,abc][j]*prod(comb(q-2,i) for q,i in zip(qs,abc))
            for abc in indices) for j in range(5)]
    print("toggle",toggle,"Newton tensor reconstructed",flush=True)

def signed_min(z,j,group):
    a,b = z.numerator,z.denominator
    return min((-1)**j*sum(c[i]*(-a)**i*b**(4-i) for i in range(5)) for c in group)

grid = sorted({Fraction(k,64) * Fraction(2)**e for k in range(64,128)
               for e in range(-13,6)})
for name, group in [(str(t),[v for (k,_),v in coeffs.items() if k==t])
                    for t in (0,1)] + [("combined",list(coeffs.values()))]:
    group = [c for c in group if any(c)]
    print(name, "nonzero coefficients",len(group), "min constant,leading:",
          min(c[0] for c in group),min(c[4] for c in group))
    prev = Fraction(0)
    for j,preferred in enumerate((Fraction(1,32),Fraction(1,4),Fraction(1)),1):
        z = preferred
        if z <= prev or signed_min(z,j,group) <= 0:
            z = next((v for v in grid if v > prev and signed_min(v,j,group)>0),None)
        if z is None:
            print("no strict separator found for sign",j)
            break
        print("z, min (-1)^j den(z)^4 C(-z):",z,signed_min(z,j,group))
        prev = z
```
