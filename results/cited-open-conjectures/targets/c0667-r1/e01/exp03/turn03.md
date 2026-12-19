```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
import networkx as nx

# Try to remove the upper bound on the larger branch's order. At x>r,
# every nontrivial partner J has diagonal resolvent >= x/(x^2-1):
# retain just its attachment vertex and one neighbor in the walk expansion.
# If this already makes F(x)<=0, neither the size nor the shape of J matters.

B = 46
D = 1 << B
D2 = D*D
HMAX = 17
TAIL = 40

def masks(G):
    return tuple(sum(1 << w for w in G[v]) for v in range(len(G)))

def forest_poly(A):
    @cache
    def p(mask):
        if not mask:
            return (1,)
        scan = mask
        while scan:
            v = scan & -scan
            scan ^= v
            nb = A[v.bit_length()-1] & mask
            if nb.bit_count() <= 1:
                a = p(mask ^ v)
                if not nb:
                    return a
                b = p(mask ^ v ^ nb)
                c = list(a) + [0]*max(0, 1+len(b)-len(a))
                for i, u in enumerate(b, 1):
                    c[i] -= u
                return tuple(c)
        raise ArithmeticError
    return p

def scaled(p):
    return tuple(c << (2*B*i) for i, c in enumerate(p))

def ev(row, y):
    a = 0
    for c in row:
        a = a*y + c
    return a

@cache
def rootcut(p, rank=1):
    # Number above m/D is determined exactly by shifted-polynomial sign
    # variations, since all roots of the squared-eigenvalue polynomial are real.
    rows = []
    row = p
    while row:
        rows.append(scaled(row))
        row = tuple(c*(len(row)-1-i) for i, c in enumerate(row[:-1]))
    def below(m):
        y = m*m
        if rank == 1:
            return any(ev(row, y) < 0 for row in rows)
        last = changes = 0
        for row in rows:
            a = ev(row, y)
            s = (a > 0) - (a < 0)
            if s:
                changes += bool(last and s != last)
                last = s
        return changes >= rank
    lo, hi = 0, 8*D
    assert below(lo) and not below(hi)
    while hi-lo > 1:
        m = (lo+hi)//2
        if below(m):
            lo = m
        else:
            hi = m
    return hi

U = {}
for n in range(21, TAIL):
    uppers = []
    for k in range((n-2)//2+1):
        ell = n-2*k
        G = nx.path_graph(ell)
        G.add_edges_from((0,v) for v in range(ell,ell+k))
        G.add_edges_from((ell-1,v) for v in range(ell+k,n))
        cp = forest_poly(masks(G))
        p = cp((1 << n)-1)
        cp.cache_clear()
        uppers.append(rootcut(p)-rootcut(p,2)+1)
    U[n] = min(uppers)

# For every n>=40, C(7,n-14) has gap <= 6^(-(n-16)/2) <= 6^-12.
U[TAIL] = (D+6**12-1)//6**12
for n in range(TAIL-1,20,-1):
    U[n] = max(U[n], U[n+1])

@lru_cache(maxsize=65536)
def homogeneous(h, p, m):
    return m**(h-2*(len(p)-1))*ev(scaled(p), m*m)

# For a required partner order, index surviving smaller branches by the
# certified radius cell. Using even accidental cell collisions is conservative.
requests = defaultdict(lambda: defaultdict(dict))
small_surv = Counter()
matched = Counter()
undecided = {}
tail_cases = []
for h in range(2, HMAX+1):
    total = 0
    for G in nx.nonisomorphic_trees(h):
        total += 1
        A = masks(G)
        mask = (1 << h)-1
        cp = forest_poly(A)
        p = cp(mask)
        cell = rootcut(p)
        minors = set(cp(mask ^ (1 << v)) for v in range(h))
        cp.cache_clear()

        def response(n):
            m = cell+U[n]
            den = homogeneous(h, p, m)
            num = min(homogeneous(h-1, pd, m) for pd in minors)
            assert den > 0 and num > 0
            return num, den  # actual response is D*num/den

        for n, (a,b) in requests[h].get(cell, {}).items():
            c,d = response(n)
            m = cell+U[n]
            matched[n,h] += 1
            if m*b*d > D2*(a*d+b*c):
                undecided[n,h,cell] = p

        for n in range(max(21, 2*h+2), TAIL+1):
            m = cell+U[n]
            a,b = response(n)
            assert m > D
            # x - x/(x^2-1) > D*a/b is necessary to improve the comet.
            if D2*(m*m-D2)*a >= m*(m*m-2*D2)*b:
                break  # decreasing U only strengthens this exclusion
            j = n-h-1
            small_surv[n,h] += 1
            if n == TAIL:
                tail_cases.append((h,p))
            entry = requests[j][cell]
            if n not in entry or a*entry[n][1] < b*entry[n][0]:
                entry[n] = a,b
    print("order", h, "trees", total,
          "surviving as smaller branch (n,count)",
          sorted((n,c) for (n,i),c in small_surv.items() if i==h),
          flush=True)

print("Unresolved sign tests after partner enumeration:", sorted(undecided.items())[:40],
      "total", len(undecided))
print("Larger trees matching a requested cell, by (n,larger order):", sorted(matched.items()))
print("Smaller branches surviving the uniform n>=40 bound:", len(tail_cases))
for j in sorted(requests):
    if j > HMAX:
        info = [(n,cell) for cell,by_n in requests[j].items() for n in by_n]
        print("Outstanding partner order", j, "requested (n, radius cell):", sorted(info)[:60],
              "total",len(info))
print("Fully excluded orders (all branch sizes):",
      [n for n in range(21, min(TAIL,2*HMAX+4))
       if not any(n0==n for n0,h,c in undecided)
       and not any(n in ent for j, by_cell in requests.items() if j>HMAX
                   for ent in by_cell.values())])
```
