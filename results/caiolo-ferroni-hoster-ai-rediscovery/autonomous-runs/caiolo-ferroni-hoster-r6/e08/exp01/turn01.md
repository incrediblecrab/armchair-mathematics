```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="fiber73_", dir="."))
source = r'''
from collections import Counter
from functools import cache
from math import comb
from time import monotonic
import sympy as sp

def points(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & mask

@cache
def span(mask):
    basis = {}
    for v in points(mask):
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    vs = [0]
    for v in basis.values():
        vs += [w ^ v for w in vs]
    return sum(1 << v for v in vs)

def dim(W):
    return W.bit_count().bit_length() - 1

hyper = [sum(1 << v for v in range(64) if (a & v).bit_count() % 2 == 0)
         for a in range(1, 64)]

@cache
def subspaces(W):
    ans = {W}
    for V in {W & H for H in hyper} - {W}:
        ans.update(subspaces(V))
    return frozenset(ans)

class Types:
    def __init__(self):
        self.rows = []
        self.q = []
        self.full = []
        self.keys = {}
        self.raw = {}

    def visit(self, F, T):
        if (F,T) in self.raw:
            return self.raw[F,T]
        W = span(F | T)
        q = dim(W)
        row = Counter()
        for U in subspaces(W):
            u = dim(U)
            G, P = F & U, T & U
            for B in subsets(P):
                if span(G | B) != U or span(B) & P != B:
                    continue
                # For a fixed kernel i-space, a lift U -> F_2^(h-i)
                # kills exactly the specified thin points B in P.
                c = (-1 if (G,B) == (F,T) else self.visit(G,B))
                for extra in subsets(P ^ B):
                    l = u - dim(span(B | extra))
                    row[c,l] += (-1)**extra.bit_count()
        terms = tuple(sorted((c,l,n) for (c,l),n in row.items() if n))
        key = (q, bool(F), T.bit_count(), terms)
        if key not in self.keys:
            p = self.keys[key] = len(self.rows)
            self.rows.append(tuple((p if c == -1 else c,l,n) for c,l,n in terms))
            self.q.append(q)
            self.full.append(bool(F))
        self.raw[F,T] = self.keys[key]
        return self.keys[key]

    def top(self, j):
        F = sum(1 << (s + 16*a) for s in (4,5,6,7,8,9,10)
                for a in range(j if s == 6 else 4))
        T = sum(1 << t for t in (1,11,14,15))
        assert dim(span(F|T)) == 6
        return self.visit(F,T)

def polynomials(ds, js):
    ts = Types()
    tops = {j:ts.top(j) for j in js}
    N = len(ts.rows)
    print("types:", N, "raw:", len(ts.raw), "row terms:", sum(map(len,ts.rows)), flush=True)
    exps = [set() for _ in range(N)]
    for row in ts.rows:
        for c,l,n in row:
            exps[c].add(l)
    nmax = max(ds) - 2
    rmax = nmax + 6
    # Each chain extends to a complete ambient binary flag. There are
    # <2^(r(r+1)/2) such flags, <=2^r subchains per flag, and each
    # product of interval polynomials has coefficient sum <=2^r.
    bits = 8*((rmax*(rmax+1)//2 + 2*rmax + 15)//8)
    base = 1 << bits
    mask = base - 1
    E = [[] for _ in range(N)]
    gb = [1]
    result = {}
    for h in range(nmax+1):
        if h:
            gb = [1] + [gb[i-1] + (gb[i] << i) for i in range(1,h)] + [1]
        A, V = {}, {}
        for p,row in enumerate(ts.rows):
            # E(i,p) is (-1)^rank times the augmented polynomial K^{-1}.
            # Aggregate lower intersection dimensions before applying the
            # small, integer-valued quotient transition table.
            vals = [(h-i, m*v) for i,(m,v) in enumerate(zip(gb,E[p])) if v]
            for l in exps[p]:
                A[p,l] = sum(v << (l*b) for b,v in vals)
                V[p,l] = sum(v << ((bits+l)*b) for b,v in vals)
            q = ts.q[p]
            r = h+q
            if h and not ts.full[p]:
                ep = 0
            elif not r:
                ep = 1
            else:
                a = sum(n*A[c,l] for c,l,n in row)
                v = sum((n*V[c,l]) << (bits*(q-ts.q[c])) for c,l,n in row)
                ep, rem = divmod(a-(v << bits), mask)
                assert rem == 0
                if h+2 in ds and p in tops.values():
                    packed = (-1)**r * (ep+v)  # H* = K^{-1} V
                    assert packed > 0
                    H = []
                    for _ in range(r):
                        H.append(packed & mask)
                        packed >>= bits
                    assert packed == 0 and H == H[::-1]
                    g = []
                    for i in range((r-1)//2+1):
                        g.append(H[i]-sum(c*comb(r-1-2*k,i-k) for k,c in enumerate(g)))
                    assert all(H[i] == sum(c*comb(r-1-2*k,i-k) for k,c in enumerate(g)
                                           if 0 <= i-k <= r-1-2*k) for i in range(r))
                    for j,t in tops.items():
                        if p == t:
                            result[h+2,j] = g
            E[p].append(ep)
            for l in exps[p]:
                A[p,l] += ep
                V[p,l] += ep
    return result

def sturm(g):
    x = sp.Symbol("t")
    p = sp.Poly.from_list(g[::-1], x, domain=sp.ZZ).primitive()[1]
    seq = [p, p.diff().primitive()[1]]
    while True:
        b = seq[-1]
        rem = -seq[-2].prem(b if b.LC() > 0 else -b)
        if rem.is_zero:
            break
        seq.append(rem.primitive()[1])
    def variations(values):
        s = [v > 0 for v in values if v]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (p.degree(), p.degree()-seq[-1].degree(),
            variations(a.LC()*(-1)**a.degree() for a in seq),
            variations(a.TC() for a in seq))

def gaps(g):
    z = sp.Symbol("z")
    p = sp.Poly.from_list([v*(-1)**i for i,v in reversed(list(enumerate(g)))],
                          z, domain=sp.ZZ).primitive()[1]
    for precision in (20,32,48):
        roots = p.intervals(eps=sp.Rational(1,10**precision), inf=0)
        assert len(roots) == p.degree() and all(m == 1 for I,m in roots)
        I = [ab for ab,m in roots]
        assert all(a > 0 for a,b in I)
        L = [int(10**12*c/b) for (a,b),(c,d) in zip(I,I[1:])]
        U = [int(10**12*d/a) for (a,b),(c,d) in zip(I,I[1:])]
        if L == U:
            return L
    raise ArithmeticError("ratio on or extremely near a grid boundary")

def run(ds,js):
    start = monotonic()
    out = polynomials(ds,js)
    assert len(out) == len(ds)*len(js)
    for (d,j),g in sorted(out.items()):
        s = sturm(g)
        print("d,j =", d,j, "positive constant:",g[0]>0, "Sturm:",s, flush=True)
        if g[0] <= 0 or s[2]-s[3] < s[1] or s[1] != s[0]:
            print("RECHECK gamma ascending:",g,flush=True)
        else:
            L = gaps(g)
            print("indexed ratio floors (increasing root magnitude):", L, flush=True)
            print("closest index (1-based), floor:",L.index(min(L))+1,min(L),flush=True)
            controls = {(20,2):1321722842108,(20,4):1326890627952,
                        (24,2):1236088201319,(24,4):1243885589593}
            if (d,j) in controls:
                assert min(L) == controls[d,j], (d,j,min(L))
    print("seconds:",round(monotonic()-start,2),flush=True)
    return out
'''
path = work / "experiment.py"
with path.open("x") as f:
    f.write(source)
print("Reusable module:", path, flush=True)
ns = {}
exec(compile(source, str(path), "exec"), ns)
controls = ns["run"]([20,24],[2,4])
```
