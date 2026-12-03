```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import prod

# Each summand is q^(E+offset) * product_k (1-q^k)^f[k].
def summand(r, gamma):
    a = 3*r - 2
    d = 2*a
    p = sum(gamma)
    E = 3*r*(r-1)//2
    f = Counter()
    shift = (0, a, 2*a-1)[p]

    def qint(k):
        f[k] += 1
        f[1] -= 1

    for k in range(1, a-1):
        qint(k)
    for k in ((a+2, a-1, d, d+1), (a, d-a, 2, d),
              (d-a, d-a+1, 2))[p]:
        qint(k)

    # In a rectangle, rotating the skew complement and reversing the
    # alphabet gives the straight complement with the same Schur function.
    comp = (3,)*(r-len(gamma)) + tuple(3-x for x in reversed(gamma))
    for shape in (comp, gamma):
        heights = [sum(w > j for w in shape) for j in range(max(shape, default=0))]
        for i, w in enumerate(shape):
            shift += i*w
            for j in range(w):
                f[d+j-i] += 1
                f[w-j+heights[j]-i-1] -= 1
    return shift-E, f

def expand(f, end):
    if end < 0:
        return []
    f = f.copy()
    m = -f.pop(1, 0)
    assert m >= 1
    v = [1]
    for j in range(1, end+1):
        v.append(v[-1]*(m+j-1)//j)
    for k, e in sorted(f.items()):
        if k > end:
            break
        for _ in range(max(e, 0)):
            for j in range(end, k-1, -1):
                v[j] -= v[j-k]
        for _ in range(max(-e, 0)):
            for j in range(k, end+1):
                v[j] += v[j-k]
    return v

# Independent 3-by-3 dual Jacobi-Trudi check on the full polynomial at q=2.
def determinant_check(r, terms):
    a = 3*r-2
    d = 2*a
    E = 3*r*(r-1)//2
    Q = lambda k: (1 << k)-1
    @cache
    def e(k):
        if not 0 <= k <= d:
            return 0
        num = prod(Q(d-i) for i in range(k))
        den = prod(Q(i+1) for i in range(k))
        assert num % den == 0
        return (num//den) << (k*(k-1)//2)
    U = (Q(a+2)*Q(a-1)*Q(d)*Q(d+1),
         (1 << a)*Q(a)*Q(d-a)*Q(2)*Q(d),
         (1 << (2*a-1))*Q(d-a)*Q(d-a+1)*Q(2))
    fac = prod(Q(i) for i in range(1, a-1))
    for gamma, off, v in terms:
        beta = [sum(w > j for w in gamma) for j in range(3)]
        det = 0
        for perm in permutations(range(3)):
            inv = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1,3))
            det += (-1)**inv * prod(e(r-i+perm[i]-beta[perm[i]]) for i in range(3))
        sg = {(): 1, (1,): e(1), (2,): e(1)**2-e(2), (1,1): e(2)}[gamma]
        assert (sum(c << j for j,c in enumerate(v)) << (E+off)) == fac*U[sum(gamma)]*sg*det

window_count = full_count = full_shapes = 0
window_min = None
negative = []
increasing = True
for r in range(3, 201):
    L, T = 2*r-1, 4*r-3
    shapes = ((), (1,), (2,), (1,1))
    data = [summand(r, g) for g in shapes]
    assert [off for off,f in data] == [0, L, T, T+2]
    full = r <= 24
    degrees = [off + sum(k*e for k,e in f.items()) for off,f in data]
    end = max(degrees) if full else T
    net = [0]*(end+1)
    terms = []
    for g, (off,f), degree in zip(shapes, data, degrees):
        v = expand(f, min(degree,end)-off)
        terms.append((g,off,v))
        sign = -1 if g == (1,) else 1
        for j,c in enumerate(v,off):
            net[j] += sign*c
    if r <= 7:
        determinant_check(r, terms)
    window = net[L:T]
    window_count += len(window)
    local_min = min(window)
    witness = (local_min,r,L+window.index(local_min))
    window_min = witness if window_min is None else min(window_min,witness)
    increasing &= all(x < y for x,y in zip(window,window[1:]))
    if full:
        full_count += len(net)
        full_shapes += 1
    for j,c in enumerate(net):
        if c < 0 and len(negative) < 10:
            negative.append((r,j,c))
    if r in (3,4,5):
        print("r, first positive contribution, first negative magnitude, net window, net at third onset:",
              r,terms[0][2][L],terms[1][2][0],window,net[T])
print("Window: r=3..200; offsets checked, minimum (value,r,j), every window strictly increasing:",
      window_count,window_min,increasing)
print("Full support: r=3..24; polynomials, coefficient positions:",full_shapes,full_count)
print("Negative witnesses (r,j,coefficient):",negative)
```
