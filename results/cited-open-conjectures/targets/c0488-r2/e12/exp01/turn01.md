```python
from itertools import count
from math import comb
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

P = IDPool()
TRUE = P.id()
cnf = [[TRUE]]

def clause(*xs):
    s = set(xs)
    if TRUE in s or any(-x in s for x in s):
        return
    cnf.append(sorted(s - {-TRUE}))

def ge(row, k):
    return TRUE if k <= 0 else -TRUE if k > len(row) else row[k-1]

def ci(j):
    a = [1]
    for d in (j, 3, 4, 4):
        b = [0] * (len(a) + d - 1)
        for i, x in enumerate(a):
            for k in range(d):
                b[i+k] += x
        a = b
    assert sum(a) == 48*j and a == a[::-1]
    return a

def mac(n, i):
    out = 0
    for k in range(i, 0, -1):
        if not n:
            break
        t = k
        while comb(t+1, k) <= n:
            t += 1
        n -= comb(t, k)
        out += comb(t+1, k+1)
    assert n == 0
    return out

def growth(rows):
    # The zero quotient is allowed, but cannot have a positive later layer.
    clause(ge(rows[0], 1), -ge(rows[1], 1))
    for i in range(1, len(rows)-1):
        for a in range(len(rows[i])+1):
            b = mac(a, i) - int(i >= 3 and a > 0)
            clause(ge(rows[i], a+1), -ge(rows[i+1], b+1))

# E[u,v] = R / ((I:u)+(v)); a three-bit mask denotes a labelled product.
E = {}
for u in range(8):
    for v in range(1, 8):
        if u & v:
            continue
        rows = [[P.id() for _ in range(c)] for c in ci(v.bit_count())]
        E[u,v] = rows
        for row in rows:
            for a, b in zip(row, row[1:]):
                clause(-b, a)
        growth(rows)
        growth([[-x for x in row[::-1]] for row in rows[::-1]])

def add_eq(z, x, y):
    # Threshold encoding of z=x+y, in both directions.
    for a in range(len(x)+1):
        for b in range(len(y)+1):
            clause(-ge(x,a), -ge(y,b), ge(z,a+b))
            clause(ge(x,a+1), ge(y,b+1), -ge(z,a+b+1))

splits = 0
for (u,v), rows in E.items():
    for w in range(1,8):
        if w == v or w & v != w:
            continue
        left, right = E[u,w], E[u|w,v^w]
        j = w.bit_count()
        for i,z in enumerate(rows):
            x = left[i] if i < len(left) else []
            y = right[i-j] if 0 <= i-j < len(right) else []
            add_eq(z,x,y)
        splits += 1

for (u,v), large in E.items():
    for (a,b), small in E.items():
        if (u,v) == (a,b) or u & a != u or b & v != b:
            continue
        for i,row in enumerate(small):
            for k,lit in enumerate(row,1):
                clause(-lit, ge(large[i],k))

root = E[0,7]
for row in root[8:]:
    clause(-ge(row,1))
cnf.extend(CardEnc.equals(lits=sum(root[:8],[]), bound=43,
                          vpool=P, encoding=EncType.totalizer).clauses)

tail_gate = {}
for t in range(1, len(root[6])+len(root[7])+1):
    g = tail_gate[t] = P.id()
    for a in range(t):
        clause(-g, ge(root[6],a+1), ge(root[7],t-a))

def swap(mask, i, j):
    return mask ^ ((1<<i)|(1<<j)) if ((mask>>i)^(mask>>j))&1 else mask

equal_gates = []
for i,j in [(0,1),(1,2)]:
    g = P.id()
    equal_gates.append(g)
    for (u,v), rows in E.items():
        other = E[swap(u,i,j),swap(v,i,j)]
        for row, rr in zip(rows,other):
            for x,y in zip(row,rr):
                clause(-g,-x,y)

print("CI profiles:", {j:ci(j) for j in (1,2,3)})
print("intervals, ordered splits, CNF variables, clauses:",
      len(E), splits, P.top, len(cnf), flush=True)
assert len(E) == 19 and splits == 18

with Solver(name="g4", bootstrap_with=cnf) as S:
    for label, assumptions in [
        ("unrestricted labels", []),
        ("L1=L2", equal_gates[:1]),
        ("L1=L2=L3", equal_gates)
    ]:
        feasible = S.solve(assumptions=assumptions+[tail_gate[8]])
        print(label, "tail >= 8:", feasible, flush=True)
        assert S.solve(assumptions=assumptions)
        lo, hi = 0, max(tail_gate)+1
        while hi-lo > 1:
            t = (lo+hi)//2
            if S.solve(assumptions=assumptions+[tail_gate[t]]):
                lo = t
            else:
                hi = t
        assert S.solve(assumptions=assumptions+([tail_gate[lo]] if lo else []))
        model = set(S.get_model())
        H = {key:tuple(sum(x in model for x in row) for row in rows)
             for key,rows in E.items()}
        h = H[0,7]
        assert sum(h) == 43 and not any(h[8:]) and h[6]+h[7] == lo
        print("maximum numerical tail:", lo, "root:", h, flush=True)
        if label == "unrestricted labels":
            print("maximizing shared profiles (colon mask, trace mask):")
            for key in sorted(H):
                print(key, H[key])
```
