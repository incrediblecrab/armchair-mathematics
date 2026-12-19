```python
from bisect import bisect_right
from collections import Counter
import sys

sys.setrecursionlimit(10000)
n, p = 8277, 4139
K = [k for k in range(1680, 3299) if k not in (2069, 2070)]
C = [1]
for k in range(n):
    C.append(C[-1] * (n-k) // (k+1))
H = [0]
for k in range(1, p):
    H.append((H[-1] + pow(k, -1, p)) % p)
assert all(((-1)**k*C[k] - 1 + 2*p*H[k]) % (p*p) == 0 for k in range(p))

# Each remaining column is (w, v*w), v=(n-2k)^2, with a known
# interval for its first coordinate. Test the exact continuous bounds
# before branching on its discrete choices.
class Bounds:
    def __init__(self, keys, lower, width):
        self.v = [(n-2*k)**2 for k in keys]
        assert all(x > y for x,y in zip(self.v, self.v[1:]))
        self.la, self.lb, self.a, self.b = [0], [0], [0], [0]
        for v,l,w in zip(self.v, lower, width, strict=True):
            assert w > 0
            self.la.append(self.la[-1] + l)
            self.lb.append(self.lb[-1] + v*l)
            self.a.append(self.a[-1] + w)
            self.b.append(self.b[-1] + v*w)

    def upper(self, m, x):
        i = bisect_right(self.a, x, 0, m+1) - 1
        if i == m:
            return self.b[m]
        return self.b[i] + (x-self.a[i])*self.v[i]

    def possible(self, m, x, y):
        x -= self.la[m]
        y -= self.lb[m]
        a, b = self.a[m], self.b[m]
        return (0 <= x <= a and 0 <= y <= b
                and y <= self.upper(m, x)
                and b-y <= self.upper(m, a-x))

def witness(support):
    support = sorted(support)
    assert support and len(support) == len(set(support)) < n+1
    moments = tuple(sum((-1)**k*C[k]*k**j for k in support) for j in range(4))
    assert moments == (0,0,0,0)
    print("COUNTEREXAMPLE n =", n, "support =", support, "original M =", moments, flush=True)
    raise SystemExit

D = [0]*len(K)
stats = Counter()
odd_roots = []
def paired(all_equal):
    fixed, free = [], []
    for k,d in zip(K,D):
        if d:
            fixed.append(k if d == 1 else n-k)
        else:
            free.append(k)
    # A differing pair has S=1; an agreeing pair has S=0 or 2.
    x0 = -sum((-1)**k*C[k]*(n-2*k) for k in fixed)
    y0 = -sum((-1)**k*C[k]*(n-2*k)**3 for k in fixed)
    w = [2*(-1)**k*C[k]*(n-2*k) for k in free]
    b = Bounds(free, [min(0,u) for u in w], [abs(u) for u in w])
    chosen = []
    def visit(m,x,y):
        if not b.possible(m,x,y):
            return
        stats["odd feasible nodes"] += 1
        if m == 0:
            assert x == y == 0
            witness(fixed + chosen + [n-k for k in chosen])
        i = m-1
        visit(i,x,y)
        chosen.append(free[i])
        visit(i,x-w[i],y-b.v[i]*w[i])
        chosen.pop()
    if all_equal:
        # Enumerating the largest occupied pair excludes only the zero profile.
        for i,k in enumerate(free):
            x = -w[i]
            y = x*b.v[i]
            if b.possible(i,x,y):
                odd_roots.append(k)
                chosen.append(k)
                visit(i,x,y)
                chosen.pop()
    else:
        visit(len(free),x0,y0)

signed = [(-1)**k*C[k] for k in K]
b = Bounds(K, [-abs(w) for w in signed], [2*abs(w) for w in signed])
# Exact joint count/harmonic reachability for the last eight decisions.
reach = [{(0,0)}]
for k in K[:8]:
    reach.append({(s+d,(h+d*H[k])%p) for s,h in reach[-1] for d in (-1,0,1)})

def even_visit(m,x,y,s,h):
    if abs(s)>m or not b.possible(m,x,y):
        return
    if m < len(reach) and (-s,(-h)%p) not in reach[m]:
        return
    stats["even feasible nodes"] += 1
    if m == 0:
        assert x == y == s == h == 0
        stats["nonzero D passing both exact moments, count and harmonic"] += 1
        paired(False)
        return
    i = m-1
    w = signed[i]
    for d in (-1,0,1):
        D[i] = d
        even_visit(i,x-d*w,y-d*w*b.v[i],s+d,(h+d*H[K[i]])%p)
    D[i] = 0

paired(True)
print("D=0: largest occupied pairs tested", len(K), "feasible roots", odd_roots, flush=True)
even_roots = []
for i,k in enumerate(K):
    # Reflection preserves the zero boundary and flips every D.
    D[i] = 1
    x = -signed[i]
    y = x*b.v[i]
    if b.possible(i,x,y):
        even_roots.append(k)
        even_visit(i,x,y,1,H[k])
    D[i] = 0

print("D!=0: largest differing pairs tested", len(K), "feasible roots", even_roots)
print("feasible nodes: even", stats["even feasible nodes"], "odd", stats["odd feasible nodes"])
print("nonzero D passing both exact moments, count and harmonic:",
      stats["nonzero D passing both exact moments, count and harmonic"])
print("Exhausted both folded branches; the only normalized completion is constant zero.")
```
