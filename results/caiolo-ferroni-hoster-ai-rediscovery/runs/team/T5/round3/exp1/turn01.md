```python
from functools import cache
from itertools import combinations
from math import comb
import sympy as s

q, u, t = s.symbols("q u t")
U = s.Poly(u, u, domain=s.ZZ)
pairs = [3, 12, 48, 192]
exceptions = {a | b for a, b in combinations(pairs, 2)} - {240}
rank = [3 if f in exceptions else min(4, f.bit_count()) for f in range(256)]
flats = [f for f in range(256) if all(rank[f | (1 << i)] > rank[f]
         for i in range(8) if not f & (1 << i))]
marks = {2: 16, 3: 1}
B = [[(-1)**i * comb(k-i, i) for i in range(k//2+1)] for k in range(9)]

@cache
def graph(mark, delete, binary):
    p = marks[mark]
    assert sum(bool(f & p) for f in exceptions) == mark
    nodes = []
    for f in flats:
        e = int(bool(f & p))
        for b in (range(1, 6) if e else range(5)):
            if delete and e and rank[f ^ p] < rank[f] and b < (3 if binary else 2):
                continue
            nodes.append((rank[f]+b-e, f, b, e))
    nodes.sort()
    assert nodes[0] == (0, 0, 0, 0) and nodes[-1] == (8, 255, 5, 1)
    edges = []
    for r, f, b, e in nodes:
        edges.append([(j, r-v, (b,e,c,h)) for j,(v,g,c,h) in enumerate(nodes)
                      if v < r and g & f == g and c <= b and h <= e
                      and not (b == c and e != h)])
    return nodes, edges

@cache
def gauss(n, k, z):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gauss(n-1,k-1,z) + z**k * gauss(n-1,k,z)

def total(b,c,z):
    return 1 if c == 0 else z**(b-c)*gauss(b-1,c-1,z)

@cache
def weights(z):
    w = {}
    for b in range(6):
        for c in range(b+1):
            for e in range(2):
                through = gauss(b-1,c-1,z) if e and c else 0
                w[b,e,c,1] = through
                w[b,e,c,0] = total(b,c,z)-through
    return w

@cache
def expected(mark, delete, z):
    p = marks[mark]
    cv = sum((-1)**f.bit_count()*U**(4-rank[f]) for f in range(256))
    mvc = sum((-1)**f.bit_count()*U**(4-rank[f|p]) for f in range(256) if not (f&p))
    mu = [1]
    for b in range(1,6):
        mu.append(-sum(total(b,c,z)*mu[c] for c in range(b)))
    ca = sum(total(5,c,z)*mu[c]*U**(5-c) for c in range(6))
    result = (cv*ca).exquo(U-1)
    if delete:
        result += mvc * (U-1)*(U-z)*(U-z**2)*(U-z**3)
    return result

def gamma(mark, delete, z):
    nodes, edges = graph(mark,delete,z==2)
    w = weights(z)
    aug, mu = [[1]], [1]
    for i in range(1,len(nodes)):
        r = nodes[i][0]
        top = i == len(nodes)-1
        g = [0]*((r-int(top))//2+1)
        m = 0
        if top:
            chi = [0]*9
        for j,k,key in edges[i]:
            n = w[key]
            m -= n*mu[j]
            if top:
                chi[k] += n*mu[j]
            sign_n = n if k%2 else -n
            for v,coef in enumerate(B[k-int(top)]):
                c = coef*sign_n
                for a,val in enumerate(aug[j]):
                    g[a+v] += c*val
        aug.append(g)
        mu.append(m)
    chi[0] = m
    assert s.Poly.from_list(chi[::-1],u,domain=s.ZZ) == expected(mark,delete,z)
    assert g[0] == m
    return tuple(g)

def interpolate(values):
    z = s.Poly(q,q,domain=s.QQ)
    basis = z**0
    ans = 0*basis
    for i in range(len(values)):
        ans += values[0]*basis
        values = [b-a for a,b in zip(values,values[1:])]
        basis = (basis*(z-(3+i))).mul_ground(s.Rational(1,i+1))
    return ans.set_domain(s.ZZ)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*d*b**3 + 18*a*b*c*d - 27*a*a*d*d

# Along nested affine ranks b >= c, multiplicity has degree <= c*(b-c)
# <= C(b,2)-C(c,2). Thus every flag has degree <= C(5,2)=10.
polys = {}
for mark in (2,3):
    for delete in (False,True):
        name = ("D" if delete else "P")+str(mark)
        binary = gamma(mark,delete,2)
        print(name,"binary gamma, disc:",binary,disc(binary),flush=True)
        samples = [gamma(mark,delete,z) for z in range(3,14)]
        g = [interpolate(list(col)) for col in zip(*samples)]
        assert tuple(a.eval(17) for a in g) == gamma(mark,delete,17)
        if not delete:
            assert tuple(a.eval(2) for a in g) == binary
        polys[name] = g
        D = disc(g)
        print("gamma rows, ascending q:", [a.all_coeffs()[::-1] for a in g])
        print("minimum shifted coefficient of each gamma row and discriminant:",
              [min(a.shift(3).all_coeffs()) for a in [*g,D]])
        print("disc degree, leading coefficient, D(3):",D.degree(),D.LC(),D.eval(3))
        print("disc isolating intervals in [3,infinity):",D.intervals(inf=3))
        print("q^10 limit gamma:",[a.nth(10) for a in g],flush=True)

for left,right in [('P3','P2'),('D2','P2'),('D3','D2')]:
    print(left+"-"+right,[s.factor((a-b).as_expr()) for a,b in zip(polys[left],polys[right])])
```
