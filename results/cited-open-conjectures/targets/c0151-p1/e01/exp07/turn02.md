```python
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from math import ceil, floor
from time import monotonic

# Try to cover ALL remaining prime orders at once. X are the four band
# endpoints after expanding each occupied distance by half a lattice cell.
P0, M, H, J, Q = 89, 3840, 960, 8, 1 << 22
pi0, eps = F(3141592653589793, 10**15), F(1, 10**15)

def atan_bounds(q):
    terms = [F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(16)]
    return sum(terms), sum(terms[:-1])

l5, u5 = atan_bounds(5)
l239, u239 = atan_bounds(239)
assert pi0 < 16*l5-4*u239 <= 16*u5-4*l239 < pi0+eps

# Rigorous table for Q*sin(2*pi*k/M)/pi.
quarter = []
for k in range(M//4+1):
    x = 2*pi0*k/M
    term = acc = x
    for i in range(1, 8):
        term *= -x*x / ((2*i)*(2*i+1))
        if i == 7:
            upper = acc
        acc += term
    quarter.append((floor(Q*max(0, acc-eps)/(pi0+eps)), ceil(Q*(upper+eps)/pi0)))

def sine(k):
    k %= M
    r = min(k, M-k)
    l, u = quarter[min(r, M//2-r)]
    return (l, u) if k <= M//2 else (-u, -l)

amp = ceil(Q/pi0)
@lru_cache(None)
def extrema(j, l, u):
    x, y = sine(j*l), sine(j*u)
    lo, hi = min(x[0], y[0]), max(x[1], y[1])
    first, last = (4*j*l+M-1)//M, 4*j*u//M
    if first+(3-first)%4 <= last: lo = -amp
    if first+(1-first)%4 <= last: hi = amp
    return lo//j, -((-hi)//j)

# Each prefix mask records the AP steps t/H with ||i*t/H|| <= r/H.
masks = []
for i in range(1, 7):
    row = [0]*(H//2+1)
    for t in range(1, H//2+1):
        r = (i*t)%H
        row[min(r, H-r)] |= 1 << t
    for r in range(1, len(row)):
        row[r] |= row[r-1]
    masks.append(row)

def inner(l, u, h):
    # For all p>=P0, [l/M+1/(2P0),u/M-1/(2P0)] lies inside
    # the unexpanded band when l,u are the respective inner endpoints.
    den = 2*M*P0
    return -((-h*(2*P0*l+M))//den), h*(2*P0*u-M)//den

def ap(k, bands):
    possible = (1 << (H//2+1))-2
    for row in masks[:k-1]:
        allowed = 0
        for l,u in bands:
            if l <= u:
                allowed |= row[u] ^ (row[l-1] if l else 0)
        possible &= allowed
        if not possible:
            return False
    return True

@lru_cache(maxsize=60000)
def other_clique(k, bands, h=120):
    # A bounded search; only an actual clique can certify a box.
    offsets = {z for l,u in bands for t in range(l,u+1) for z in (t,h-t)}
    S = sum(1 << z for z in offsets)
    twice = S | (S << h)
    budget = 600
    def extend(cand, need):
        nonlocal budget
        if need == 1: return bool(cand)
        while cand.bit_count() >= need and budget:
            bit = cand & -cand
            cand ^= bit
            budget -= 1
            if extend(cand & (twice >> (h-(bit.bit_length()-1))), need-1):
                return True
        return False
    return extend(S,k-1)

# Bound s+/p^2 from above by degree/p minus the negative Fourier mass.
# The continuous coefficient on the expanded bands equals the discrete
# normalized coefficient times sinc(pi*j/p), a number in (0,1].
def certify(L, U):
    q = 2*min(U[3]-L[0], U[1]-L[0]+U[3]-L[2])/M  # never used in decisions
    qnum = 2*min(U[3]-L[0], U[1]-L[0]+U[3]-L[2])
    s = qnum*Q**2
    den = M*Q**2
    bands = (inner(U[0],L[1],H), inner(U[2],L[3],H))
    for j in range(J+1):
        if j:
            coef = sum(extrema(j,L[i],U[i])[i%2] * (1 if i%2 else -1)
                       for i in range(4))
            s -= 2*M*min(0,coef)**2
        k = next((w for w in range(3,8) if w*w*s <= (w-1)**2*den), 8)
        if k == 3:
            # For omega=2 use the triangle-free theorem of the second paper.
            return ("triangle-free or threshold for 3", j)
        if k <= 7 and ap(k,bands):
            return ("AP clique "+str(k), j)
        if j == J and k <= 7 and max(u-l for l,u in zip(L,U)) <= M//40:
            small = (inner(U[0],L[1],120),inner(U[2],L[3],120))
            if other_clique(k,small):
                return ("grid clique "+str(k), j)
    return None

start = monotonic()
left = (M*(P0-4))//(8*P0)
todo = [((left,)*4,(M//2,)*4)]
nodes = 0
hist, modes = Counter(), Counter()
failure = None
while todo and monotonic()-start < 215:
    L, U = todo.pop()
    L = tuple(max(L[:i+1]) for i in range(4))
    U = tuple(min(U[i:]) for i in range(4))
    if any(l>u for l,u in zip(L,U)):
        continue
    nodes += 1
    success = certify(L,U)
    if success:
        hist[success[0]] += 1
        modes[success[1]] += 1
        continue
    i = max(range(4),key=lambda j: U[j]-L[j])
    if U[i]-L[i] <= 1:
        failure = (L,U)
        break
    mid = (U[i]+L[i])//2
    todo.append((L[:i]+(mid,)+L[i+1:],U))
    todo.append((L,U[:i]+(mid,)+U[i+1:]))
print("all p>=89 covered:", not todo and failure is None, "nodes", nodes,
      "pending",len(todo),"first failed box (denominator M)",failure)
print("certified leaves", sorted(hist.items()), "last Fourier mode",sorted(modes.items()))
```
