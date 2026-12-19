```python
from collections import Counter
from functools import cache
from itertools import permutations

def parts(n, cap=None):
    if not n:
        yield ()
        return
    for a in range(min(n, n if cap is None else cap), 0, -1):
        for b in parts(n-a, a):
            yield (a,) + b

def stat(mu):
    return sum(i*a for i, a in enumerate(mu))

def rep(mu, d):
    n = sum(mu)
    b = sorted(d*i+a for i, a in enumerate(mu + (0,)*(n-len(mu))))
    v = tuple(x-d*i for i, x in enumerate(b))
    assert min(v) >= 0 and all(0 <= a-b <= d for a,b in zip(v,v[1:]+(0,)))
    return tuple(filter(None, v))

@cache
def qints(widths):
    if not widths:
        return (1,)
    p = qints(widths[:-1])
    w = widths[-1]
    out = [0]*(len(p)+w-1)
    for i, x in enumerate(p):
        for j in range(w):
            out[i+j] += x
    return tuple(out)

def add_product(out, shift, sign, widths):
    if sign:
        for i, a in enumerate(qints(tuple(sorted(w for w in widths if w != 1)))):
            out[shift+i] += sign*a

# Exact normalized monomial coefficients from (13) of Haglund-Wilson,
# with the filling diagram transposed as required there.
def filling_data(mu, alpha):
    h = tuple(sum(a > j for a in mu) for j in range(mu[0]))
    cells = [(r,c) for r in reversed(range(len(h))) for c in range(h[r])]
    n = len(cells)
    attacks = [[j for j,(s,b) in enumerate(cells[:i])
                if s == r or (s == r+1 and b > c)]
               for i,(r,c) in enumerate(cells)]
    above = {i:cells.index((r+1,c)) for i,(r,c) in enumerate(cells)
             if (r+1,c) in cells}
    arm = [h[r]-c-1 for r,c in cells]
    leg1 = [1+sum(a > c for a in h[r+1:]) for r,c in cells]
    cnt, word, hist = list(alpha), [], Counter()
    def visit(i, maj, inv, eq):
        if i == n:
            assert inv >= 0
            hist[maj, inv, eq] += 1
            return
        av = [word[j] for j in attacks[i]]
        u = above.get(i)
        for x,m in enumerate(cnt):
            if not m or x in av:
                continue
            descent = u is not None and word[u] > x
            same = u is not None and word[u] == x
            cnt[x] -= 1
            word.append(x)
            visit(i+1, maj+(leg1[u] if descent else 0),
                  inv+sum(y>x for y in av)-(arm[u] if descent else 0),
                  eq+((leg1[u], arm[u]+1),) if same else eq)
            word.pop()
            cnt[x] += 1
    visit(0,0,0,())
    return hist

def normalized_monomial(hist, n, d):
    # Computes q^{d(n+n(mu))} times the (q-1)^{-n}-normalized coefficient.
    out = Counter()
    for (maj,inv,eq), multiplicity in hist.items():
        shift, sign = maj+d*inv, multiplicity
        widths = [d]*(n-len(eq))
        for l,a in eq:
            s = l-d*a
            if s == 0:
                sign = 0
                break
            shift += d+min(s,0)
            sign *= 1 if s < 0 else -1
            widths.append(abs(s))
        add_product(out, shift, sign, widths)
    return {i:x for i,x in out.items() if x}

def monomial_to_schur(lam):
    # [s_lam]m_kappa = [x^(lam+delta)] Delta(x) m_kappa(x).
    m = len(lam)
    row = Counter()
    for p in permutations(range(m)):
        a = [v+p[i]-i for i,v in enumerate(lam)]
        if min(a) < 0:
            continue
        parity = sum(b>c for i,b in enumerate(p) for c in p[i+1:]) % 2
        row[tuple(sorted(filter(None,a), reverse=True))] += (-1)**parity
    return {k:x for k,x in row.items() if x}

def diagonal(mu, d):
    shift = d*(sum(mu)+stat(mu))
    sign, widths = 1,[]
    for i,a in enumerate(mu):
        for j in range(a):
            s = a-1-j-d*(1+sum(b>j for b in mu[i+1:]))
            if not s:
                return {}
            shift += min(s,0)
            sign *= 1 if s < 0 else -1
            widths.append(abs(s))
    out = Counter()
    add_product(out, shift, sign, widths)
    return dict(out)

totals = Counter()
for n in range(1,8):
    ps = list(parts(n))
    A = {l:monomial_to_schur(l) for l in ps}
    vectors = {}
    counts = Counter()
    for mu in ps:
        hists = {a:filling_data(mu,a) for a in ps}
        for d in range(1, 2*n+1):
            M = {a:normalized_monomial(h,n,d) for a,h in hists.items()}
            row = {}
            for l in ps:
                z = Counter()
                for a,c in A[l].items():
                    for i,x in M[a].items():
                        z[i] += c*x
                row[l] = {i:x for i,x in z.items() if x}
                counts["coordinates"] += 1
                counts["nonzero"] += bool(row[l])
                for i,x in row[l].items():
                    if x < 0:
                        print("NEGATIVE C:",mu,l,d,i-d*(n+stat(mu)),x,flush=True)
                        raise SystemExit
            assert row[mu] == diagonal(mu,d), (mu,d,row[mu],diagonal(mu,d))
            vectors[mu,d] = row
    for (mu,d), row in vectors.items():
        nu = rep(mu,d)
        if nu != mu:
            counts["nontrivial_vectors"] += 1
            counts["nontrivial_coordinates"] += len(ps)
            if row != vectors[nu,d]:
                l = next(l for l in ps if row[l] != vectors[nu,d][l])
                print("SORTING FAILURE",mu,nu,d,l,row[l],vectors[nu,d][l])
                raise SystemExit
    totals.update(counts)
    print("n",n,dict(counts),flush=True)
    if n == 7:
        mu,d = (5,2),2
        nu = rep(mu,d)
        l = (3,2,2)
        print("benchmark mu,nu,d,lambda,normalized coefficients:",
              mu,nu,d,l,sorted(vectors[mu,d][l].items()),flush=True)
print("TOTAL",dict(totals))
```
