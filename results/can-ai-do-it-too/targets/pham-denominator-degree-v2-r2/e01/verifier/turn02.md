```python
from collections import Counter
import sympy as S

x = S.symbols("x")
C, D = "WBB", "WWBB"
P = (C+D)*2 + (D+C)*2
p = len(P)
rot = [P[i:]+P[:i] for i in range(p)]
assert len(set(rot)) == p
print("word and least period:", P, p)

def transfer(s):
    w = rot[s]
    m = next(j+1 for j in range(p)
             if w[j-1]+w[j]+w[(j+1)%p] == "BBW")
    rows = tuple(i-int(b=="B") for i,b in enumerate(w[:m],1))
    a = rows[-1]
    prev = -int(w[-1]=="B")
    assert rows.count(a)==1 and prev<a and m+1==a+2
    f, e = Counter(), Counter()

    # Untouched original row v=i-bit[i] has size kp-v+t at time t.
    # After playing u, the next choice is legal precisely if v<=u+2.
    # New rows start at size 1 and cannot be played at fixed depth as k grows.
    def visit(left, u, depth):
        if depth:
            f[depth] += 1
            if a not in left:
                e[depth] += 1
        for v in sorted(set(left)):
            if v <= u+2:
                j = left.index(v)
                visit(left[:j]+left[j+1:], v, depth+1)
    visit(rows, prev, 0)

    # The first right row has coordinate a+2. A nonempty right history
    # can only be inserted immediately after a, and cannot resume once a
    # left row is played. Conversely any such insertion is legal: the
    # first returning left row is <=a-1. Thus e counts insertion sites
    # exactly, including all possible left suffixes after the insertion.
    poly = lambda c: sum(n*x**d for d,n in c.items())
    return poly(f), poly(e), (s+m)%p

tr = [transfer(s) for s in range(p)]
starts = sorted({t for f,e,t in tr})
print("full block (s, f, e, next):", [(s,*tr[s]) for s in starts])
V = S.expand(1-S.prod(tr[s][1] for s in starts))
U = {}
for s in starts:
    t, weight, val, used = s, 1, 0, set()
    while t not in used:
        used.add(t)
        f,e,t = tr[t]
        val += weight*f
        weight *= e
    assert t==s and used==set(starts)
    U[s] = S.expand(val)  # V times the nonempty-history series
raw = S.Poly((1-x)*(p*V+sum(f*V+e*U[t] for f,e,t in tr)), x)
den = S.Poly(V,x)
g = raw.gcd(den)
n,q = raw.exquo(g),den.exquo(g)
assert abs(q.TC())==1
n,q = n.mul_ground(q.TC()),q.mul_ground(q.TC())
print("V:", S.factor(V), "cancel:", S.factor(g.as_expr()))
print("reduced Q:", S.factor(q.as_expr()), "degree:", q.degree())
print("reduced N ascending:", n.all_coeffs()[::-1], "gcd:", n.gcd(q).as_expr())

# Independent ordinary-partition BFS; delete one distinct eligible size z,
# raise all surviving rows by 1, and pad with ones to length z.
roots = set()
for w in rot:
    r = tuple(3*p-i+int(b=="B") for i,b in enumerate(w*3,1))
    roots.add(tuple(z for z in r if z))
def pred(r):
    for j,z in enumerate(r):
        if z < len(r)-1:
            break
        if not j or z != r[j-1]:
            yield tuple(v+1 for v in r[:j]+r[j+1:])+(1,)*(z-len(r)+1)
seen, front, levels = set(roots), roots, []
for d in range(9):
    levels.append(len(front))
    if d<8:
        front = {v for r in front for v in pred(r)}-seen
        seen.update(front)
assert all(sum(q.nth(j)*levels[d-j] for j in range(d+1))==n.nth(d)
           for d in range(len(levels)))
print("direct BFS:", levels)
```
