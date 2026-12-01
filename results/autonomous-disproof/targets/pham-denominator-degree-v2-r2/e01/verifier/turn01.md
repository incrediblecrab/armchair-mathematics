```python
from functools import cache
import sympy as S

x = S.symbols("x")
C, D = "WBB", "WWBB"
P = (C+D)*2 + (D+C)*2
p = len(P)
rot = [P[s:]+P[:s] for s in range(p)]
assert len(set(rot)) == p
print("P, period:", P, p)

# Row i of a recurrent partition has size kp-u[i], u[i]=i-bit[i]
# (i starts at 1). After t reverse moves an untouched row has gained t.
# A move choosing u leaves a partition of length kp-u+t. Therefore the
# next original row v is legal iff v <= u+2. The initial bound is the
# same rule with previous u = -bit[p]. Equal coordinates are one choice.
@cache
def words(rows, prev):
    total = 1
    for v in set(rows):
        if v <= prev+2:
            j = rows.index(v)
            total += x*words(rows[:j]+rows[j+1:], v)
    return S.expand(total)

def transfer(s):
    w = rot[s]
    prev = -int(w[-1] == "B")
    # Cut just after the last B of the first BB run ending in this phase.
    m = next(i+1 for i in range(p) if w[i-1]+w[i]+w[(i+1)%p] == "BBW")
    rows = tuple(i-int(b=="B") for i,b in enumerate(w[:m],1))
    a = rows[-1]
    assert prev < a and rows.count(a)==1 and w[m%p]=="W"
    # The first coordinate to the right is a+2. Entry requires playing a;
    # after returning left, all remaining coordinates are <=a-1, so a
    # second entry is impossible. On return any remaining left row is legal.
    @cache
    def cross(rows, prev):
        total = 0
        for v in set(rows):
            if v <= prev+2:
                j = rows.index(v)
                rest = rows[:j]+rows[j+1:]
                total += x*(words(rest,a) if v==a else cross(rest,v))
        return S.expand(total)
    # U_s counts nonempty histories; U_s=f+e*U_next. Shifting the
    # right coordinates down by m sends previous coordinate a to -1.
    return words(rows,prev)-1, cross(rows,prev), (s+m)%p

tr = [transfer(s) for s in range(p)]
starts = sorted({t for f,e,t in tr})
print("block transfers (start, block, f, e):")
for s in starts:
    f,e,t = tr[s]
    print(s, rot[s][:(t-s)%p], f, e)

V = S.expand(1-S.prod(tr[s][1] for s in starts))
U_num = {}
for s in starts:
    t, prod, acc, visited = s, 1, 0, []
    while t not in visited:
        visited.append(t)
        f,e,t = tr[t]
        acc += prod*f
        prod *= e
    assert t == s and set(visited) == set(starts)
    U_num[s] = S.expand(acc)
# All reverse histories (empty included) count each vertex at level <=d
# exactly once at length d, since beta determines its entire forward path.
raw = S.Poly(S.expand((1-x)*(p*V+sum(f*V+e*U_num[t] for f,e,t in tr))),x)
den = S.Poly(V,x)
g = S.gcd(raw,den)
n,q = raw.exquo(g),den.exquo(g)
n,q = n.mul_ground(q.TC()),q.mul_ground(q.TC())
assert q.TC()==1
print("unreduced denominator:", S.factor(V))
print("cancelled:", S.factor(g.as_expr()))
print("reduced Q:", S.factor(q.as_expr()))
print("N ascending:", n.all_coeffs()[::-1])
print("degree Q, gcd:", q.degree(), S.gcd(n,q).as_expr())

# Independent small-depth check on ordinary finite partitions, with no
# coordinate compression: construct all distinct beta-preimages and BFS.
k = 3
roots = set()
for w in rot:
    rows = tuple(p*k-i+int(b=="B") for i,b in enumerate(w*k,1))
    roots.add(tuple(v for v in rows if v))
def predecessors(rows):
    for j,z in enumerate(rows):
        if z < len(rows)-1:
            break
        if j and rows[j-1]==z:
            continue
        yield tuple(v+1 for v in rows[:j]+rows[j+1:])+(1,)*(z-len(rows)+1)
seen, front = set(roots), roots
coeff = []
for d in range(9):
    coeff.append(len(front))
    if d < 8:
        front = {v for r in front for v in predecessors(r)}-seen
        seen.update(front)
assert all(sum(q.nth(j)*coeff[d-j] for j in range(d+1))==n.nth(d)
           for d in range(len(coeff)))
print("ordinary-partition BFS levels:", coeff)
```
