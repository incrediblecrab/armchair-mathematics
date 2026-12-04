```python
from fractions import Fraction as F
from functools import cache
from itertools import permutations, product
from math import factorial, prod

T = ((1,0),(0,1),(-1,-1))
H = ((1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1))
O = (0,0)

@cache
def words(counts):
    if not any(counts):
        return ((),)
    out = []
    for i,c in enumerate(counts):
        if c:
            rest = counts[:i] + (c-1,) + counts[i+1:]
            out.extend((i,)+w for w in words(rest))
    return tuple(out)

# Check the link of E=[(0,0,0^n),(0,0,1^n)] from the actual full paths.
# Modulo the cone over E, the cube coordinates are taken modulo R*1.
def link_check(V,n):
    s = len(V)
    def project(x):
        return x[:4]+tuple(a-x[-1] for a in x[4:-1])
    e0, e1 = O+O+(0,)*n, O+O+(1,)*n
    actual, predicted = set(), set()
    total = incident = 0
    for i,j in product(range(s),repeat=2):
        f = (O,V[i],V[(i+1)%s])
        b = (V[(j+1)%s],V[j],O)
        for w in words((2,2)+(1,)*n):
            pos = [0]*(2+n)
            vert = [f[0]+b[0]+(0,)*n]
            for z in w:
                pos[z] += 1
                vert.append(f[pos[0]]+b[pos[1]]+tuple(pos[2:]))
            total += 1
            if e0 in vert and e1 in vert:
                incident += 1
                actual.add(frozenset(project(x) for x in vert if x not in (e0,e1)))
        for pi in permutations(range(n)):
            rays = [project(x+O+(0,)*n) for x in f[1:]]
            rays += [project(O+x+(0,)*n) for x in b[:2]]
            for k in range(1,n):
                rays.append(project(O+O+tuple(int(z in pi[:k]) for z in range(n))))
            predicted.add(frozenset(rays))
    assert actual == predicted and len(actual) == incident == s*s*factorial(n)
    print("full staircase and diagonal link:",(s,n),total,incident)

link_check(T,3)
link_check(H,3)

# Evaluate a divisor's top power on the complete link fan, using exact
# cone localization in the ordinary lattice. Each local basis is unimodular.
# Polygon support function: value 1 on each sector ray; add over factors.
def det(u,v):
    return u[0]*v[1]-u[1]*v[0]

def block_top(V,r):
    s = len(V)
    ans = F(0)
    shuffles = words((2,)*r)
    for sector in product(range(s), repeat=r):
        ab = []
        for i,j in enumerate(sector):
            u,v = V[j],V[(j+1)%s]
            assert det(u,v) == 1
            q = (7**(2*i),7**(2*i+1))
            ab.append((det(q,v),det(u,q)))
        # In a path simplex the rays are prefix sums of the step vectors.
        # The coordinates of q in that ray basis are successive differences.
        local = F(0)
        for w in shuffles:
            seen = set()
            step_coords = []
            for i in w:
                a,b = ab[i]
                step_coords.append(b if i in seen else a+b)
                seen.add(i)
            c = [x-y for x,y in zip(step_coords, step_coords[1:]+[0])]
            local += F(1,prod(c))
        assert local == F(1,prod(a*b for a,b in ab))
        ans += local * sum(a+b for a,b in ab)**(2*r)
    expected = factorial(2*r)*(F(9,2) if s == 3 else F(3))**r
    assert ans == expected
    return ans

# Cube support function on R^n/R*1: sum_{i<j}|x_i-x_j|.
@cache
def braid_top(n):
    ans = F(0)
    for pi in permutations(range(n)):
        q = [i*i+3*i for i in pi]
        c = [x-y for x,y in zip(q,q[1:])]
        linear = sum((n-1-2*i)*x for i,x in enumerate(q))
        ans += F(linear**(n-1),prod(c))
    vol = 1 if n == 1 else 2**(n-1)*n**(n-2)
    assert ans == factorial(n-1)*vol
    return ans

for V,r,ns in [(T,1,(1,3,5)),(H,1,(3,5)),(H,2,(1,3)),(H,3,(1,))]:
    block = block_top(V,r)
    for n in ns:
        D = 4*r+n-1
        multinomial = factorial(D)//(factorial(2*r)**2*factorial(n-1))
        top = multinomial*block**2*braid_top(n)
        assert top.denominator == 1 and top > 0
        print("invariant degree-one class, exact top self-intersection:",
              (len(V),r,n),"degree",D,"value",int(top))

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return v

# Individual traces, kept separate from the trivial multiplicity.
# Triangle: bare block swap and a complemented 5-cycle, ordinary lattice.
D = mul(mul([1,-1],[1,0,-2,0,1]),[1,0,0,0,0,1])
fixed = [0 if k%2 else 1+3*k*(k+1)//2 for k in range(14)]
trace = mul(D,fixed)[:14]
assert trace[3] == -8 and not any(trace[10:])
print("triangle n=5 swap + 5-cycle trace:",trace[:10])

# Hexagon r=2, n=1: unswapped, one 60-degree rotation on every plane.
D = [1]
for _ in range(4):
    D = mul(D,[1,-1,1])
trace = mul(mul(D,[1,-2,1]), list(range(1,14)))[:13]
assert trace[7] == -4 and trace[:9] == D and not any(trace[9:])
print("hexagon r=2 n=1 simultaneous rotations trace:",trace[:9])
```
