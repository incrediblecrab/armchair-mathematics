```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt
import networkx as nx

D = 1 << 46

# Above 2 the eliminated comet interior is positive definite. The two
# increasing Schur eigenvalues have their zeros at lambda_1 and lambda_2.
def comet_root(k, ell, parity):
    def sign_at(b):
        # P_j = D^j det((b/D)I - A(P_j)).
        prev, cur = 0, 1
        for _ in range(ell - 2):
            prev, cur = cur, b * cur - D * D * prev
        return ((b*b - k*D*D)*cur - b*D*D*prev
                + parity*b*D**(ell-1))
    lo, hi = 2*D, 5*D
    assert sign_at(lo) < 0 < sign_at(hi)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if sign_at(mid) <= 0:
            lo = mid
        else:
            hi = mid
    assert sign_at(lo) < 0 < sign_at(hi)
    return lo, hi

U = {}
for n in range(27, 33):
    choices = []
    for k in (5, 6):
        ell = n-2*k
        R = comet_root(k, ell, -1)
        beta = comet_root(k, ell, +1)
        choices.append((R[1]-beta[0], k, beta, R))
    u, k, beta, R = min(choices)
    U[n] = u
    print("comet n,k,D*lambda2 interval,D*lambda1 interval,D*U:",
          n, k, beta, R, u)
    assert 4096*(7*u*D + u*u) < D*D

# Pack the matching counts in base 2^16. No carry: a half has <=15
# edges, hence <=2^15 edge subsets. The root-deleted forest is kept too.
B = 1 << 16
def rooted_data(adj, root, need_code=False):
    h = len(adj)
    par = [-1]*h
    par[root] = root
    order = [root]
    for v in order:
        for w in adj[v]:
            if w != par[v]:
                par[w] = v
                order.append(w)
    z, deleted = [1]*h, [1]*h
    codes = [[] for _ in adj] if need_code else None
    for v in reversed(order[1:]):
        p = par[v]
        z[p] = z[p]*z[v] + B*deleted[p]*deleted[v]
        deleted[p] *= z[v]
        if need_code:
            codes[p].append("(" + "".join(sorted(codes[v])) + ")")
    code = "(" + "".join(sorted(codes[root])) + ")" if need_code else None
    return z[root], deleted[root], code

# chi(x) = x^(h mod 2) q(x^2); coefficients of q in descending order.
def poly(z, h):
    return [(-1 if i & 1 else 1)*((z >> (16*i)) & (B-1))
            for i in range(h//2+1)]

def ev(p, x):
    v = 0
    for c in p:
        v = v*x+c
    return v

def rational_ev(p, a, b):
    v, scale = p[0], 1
    for c in p[1:]:
        scale *= b
        v = v*a+c*scale
    return v

def above_all_roots(p, m):
    # All Taylor coefficients of q(m+t) are positive iff all roots < m,
    # since q is monic and real-rooted. Strictly excludes a pole at m.
    while p:
        out, v = [], 0
        for c in p:
            v = v*m+c
            out.append(v)
        if v <= 0:
            return False
        p = out[:-1]
    return True

def sg(v):
    return (v > 0) - (v < 0)

def upper_sign(p, m, u):
    # Exact sign at (sqrt(m)+u/D)^2 in Q(sqrt(m)), including m=9.
    den = D*D
    y0, y1 = m*den+u*u, 2*u*D
    a, b, scale = p[0], 0, 1
    for c in p[1:]:
        scale *= den
        a, b = a*y0+m*b*y1+c*scale, a*y1+b*y0
    if not b or sg(a) == sg(b):
        return sg(a)
    if not a:
        return sg(b)
    return sg(a)*sg(a*a-m*b*b)

def response(qm, dm, h, m):
    return Fraction(qm, dm*(m if h % 2 == 0 else 1))

control = []
for leaves in (12, 15):
    g = nx.star_graph(leaves)
    adj = [tuple(g[v]) for v in range(len(g))]
    z, dz, _ = rooted_data(adj, 0)
    h = len(g)
    control.append(response(ev(poly(z,h),10), ev(poly(dz,h-1),10), h,10))
assert control == [Fraction(-1,5), Fraction(-1,2)]
print("double-star control:", *control, "product times 10:", 10*control[0]*control[1])

pools = defaultdict(lambda: defaultdict(list))
for h, expected in ((13,1301), (14,3159), (15,7741), (16,19320)):
    ns = [n for n in U if 13 <= n-h <= 16]
    total = 0
    for G in nx.nonisomorphic_trees(h):
        total += 1
        adj = [tuple(G[v]) for v in range(h)]
        z, _, _ = rooted_data(adj, 0)
        q = poly(z,h)
        windows = []
        for m in range(5,13):
            qm = ev(q,m)
            if qm >= 0:
                continue
            # Necessary for an eligible port: by interlacing only the
            # Perron root can exceed s, and (s+U)^2 < m+1/4096.
            if rational_ev(q,4096*m+1,4096) <= 0:
                continue
            good = [n for n in ns if upper_sign(q,m,U[n]) > 0]
            if good:
                windows.append((m,qm,good))
        if not windows:
            continue
        seen = set()
        for a in range(h):
            _, dz, code = rooted_data(adj,a,True)
            if code in seen:
                continue
            seen.add(code)
            qd = poly(dz,h-1)
            for m,qm,good in windows:
                if not above_all_roots(qd,m):
                    continue
                f = response(qm,ev(qd,m),h,m)
                for n in good:
                    pools[n,m,h][f].append(code)
    assert total == expected
    print("unrooted halves exhausted:", h,total, flush=True)

for n in U:
    eligible, matches, examples = Counter(), Counter(), []
    for m in range(5,13):
        for h in range(13,17):
            j = n-h
            if not 13 <= j <= 16:
                continue
            left = pools[n,m,h]
            eligible[m] += sum(map(len,left.values()))
            if h > j:
                continue
            right = pools[n,m,j]
            for f, A in left.items():
                other = 1/(m*f)
                if other not in right or (h == j and f > other):
                    continue
                C = right[other]
                if h == j and f == other:
                    count = len(A)*(len(A)+1)//2
                else:
                    count = len(A)*len(C)
                matches[m] += count
                if len(examples) < 4:
                    examples.append((m,h,j,str(f),str(other),A[0],C[0]))
    print("n =", n, "eligible rooted halves by m=5..12:", [eligible[m] for m in range(5,13)],
          "exact unordered reciprocal matches:", [matches[m] for m in range(5,13)],
          "total:", sum(matches.values()), "example rooted codes:", examples)
```
