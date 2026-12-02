```python
from itertools import combinations
from collections import defaultdict, Counter
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

# Vertex 5 denotes infinity. Use all 15 oriented edge rows.
faces = list(combinations(range(6), 3))
edges = list(combinations(range(6), 2))
D = np.zeros((15, 20), dtype=np.int32)
for j, (a, b, c) in enumerate(faces):
    for e, v in [((b, c), 1), ((a, c), -1), ((a, b), 1)]:
        D[edges.index(e), j] = v

def face(*a):
    return tuple(sorted(a))

T = {face(5, i, (i+1)%5) for i in range(5)}
T |= {face(i, (i+2)%5, (i+3)%5) for i in range(5)}
swap = [1, 0, 2, 3, 4, 5]
T1 = {face(*(swap[i] for i in f)) for f in T}
base = T | T1 | {(0, 1, 2)}
extra = sorted(set(faces) - base)
assert (len(T), len(T & T1), len(base), len(extra)) == (10, 6, 15, 5)
print("Optional faces (5=infinity):", dict(zip("ABCDE", extra)), flush=True)

def sizes(n):
    a = np.zeros(1 << n, dtype=np.int8)
    for i in range(n):
        b = 1 << i
        a[b:2*b] = a[:b] + 1
    return a

def ranks(p):
    # Eliminate once. The number of kernel vectors supported inside S
    # is exactly p**(|S|-rank(S)), even for S empty.
    A = D.copy() % p
    piv = []
    for j in range(20):
        i = len(piv)
        h = np.flatnonzero(A[i:, j])
        if not len(h):
            continue
        u = i + h[0]
        A[[i, u]] = A[[u, i]]
        A[i] = A[i] * pow(int(A[i, j]), -1, p) % p
        factors = A[:, j].copy()
        factors[i] = 0
        A = (A - factors[:, None] * A[i]) % p
        piv.append(j)
    free = sorted(set(range(20)) - set(piv))
    N = np.zeros((len(free), 20), dtype=np.int32)
    N[:, free] = np.eye(len(free), dtype=np.int32)
    N[:, piv] = -A[:len(piv), free].T % p
    assert len(piv) == 10 and not np.any((D @ N.T) % p)
    words = np.zeros((1, 20), dtype=np.int32)
    for b in N:
        words = np.concatenate([(words + k*b) % p for k in range(p)])
    masks = (words != 0) @ (1 << np.arange(20, dtype=np.int64))
    counts = np.bincount(masks, minlength=1 << 20)
    for i in range(20):
        v = counts.reshape(-1, 2, 1 << i)
        v[:, 1] += v[:, 0]
    lookup = np.full(p**len(free)+1, -1, dtype=np.int8)
    for k in range(len(free)+1):
        lookup[p**k] = k
    nullity = lookup[counts]
    assert nullity.min() >= 0
    return sizes(20) - nullity

def lift(fs):
    a = np.zeros(1 << len(fs), dtype=np.int32)
    for i, f in enumerate(sorted(fs)):
        b = 1 << i
        a[b:2*b] = a[:b] | (1 << faces.index(f))
    return a

def dual_chow(rk):
    n = len(rk).bit_length() - 1
    r = int(rk[-1])
    flat = np.ones(len(rk), dtype=bool)
    for i in range(n):
        v = rk.reshape(-1, 2, 1 << i)
        flat.reshape(-1, 2, 1 << i)[:, 0] &= v[:, 1] > v[:, 0]
    L = [np.flatnonzero(flat & (rk == k)) for k in range(r+1)]
    assert L[0].tolist() == [0] and L[r].tolist() == [len(rk)-1]

    # c[F]=(W^-1)[0,F], W[E,F]=(-1)^d(1+x+...+x^d).
    # Subset zeta sums collect c[E] separately at each source rank.
    c = [np.zeros((len(idx), k+1), dtype=np.int64) for k, idx in enumerate(L)]
    c[0][0, 0] = 1
    h = [0]*(r+1)
    bound = 0
    for k in range(r+1):
        bound += len(L[k])*int(np.abs(c[k]).max())
        assert (r+1)*bound < 2**63-1  # bounds all zeta sums and shifted additions
        d = r-k
        for j, a in enumerate(c[k].sum(axis=0)):
            h[d+j] += (-1)**d * int(a)
        if k == r:
            break
        z = np.zeros((k+1, len(rk)), dtype=np.int64)
        z[:, L[k]] = c[k].T
        for i in range(n):
            v = z.reshape(k+1, -1, 2, 1 << i)
            v[:, :, 1] += v[:, :, 0]
        for j in range(k+1, r+1):
            d = j-k
            term = z[:, L[j]].T
            if d % 2 == 0:
                term = -term
            for e in range(d+1):
                c[j][:, e:e+k+1] += term
    assert h.pop() == 0 and h == h[::-1]
    # Independent constant-coefficient check by the spanning-subset formula for mu.
    parity = sizes(n)[rk == r] & 1
    assert h[0] == (-1)**r * (len(parity) - 2*int(parity.sum()))
    rem = h.copy()
    g = []
    for k in range((r-1)//2+1):
        g.append(rem[k])
        for j in range(r-2*k):
            rem[k+j] -= g[-1]*comb(r-1-2*k, j)
    assert not any(rem)
    return tuple(h), tuple(g), sum(map(len, L))

def uniform_h(r, n):
    # Proposition 6.9, independent of the inversion.
    h = [comb(n-1, r-1)] + [0]*(r-1)
    euler = [1]
    for j in range(r-1):
        if j:
            old = euler
            euler = [((k+1)*old[k] if k < len(old) else 0)
                     + ((j-k)*old[k-1] if k else 0) for k in range(j)]
        a = comb(n, j)*comb(n-j-1, r-j-1)
        for k, u in enumerate(euler):
            for b in range(1, r-j):
                h[b+k] += a*u
    return tuple(h)

t = sp.symbols("t")
def sturm(coeff):
    P = sp.Poly.from_list(list(reversed(coeff)), t, domain=sp.QQ)
    Q = P.exquo(P.gcd(P.diff()))
    seq = Q.sturm()
    def variations(signs):
        return sum(a != b for a, b in zip(signs, signs[1:]))
    left = [sp.sign(s.LC())*(-1)**s.degree() for s in seq]
    right = []
    for s in seq:
        (k,), a = s.terms()[-1]
        right.append(sp.sign(a)*(-1)**k)  # sign at 0 from the left
    return Q.degree(), variations(left), variations(right), int(Q.eval(0) == 0)

R = {p: ranks(p) for p in (2, 3)}
for p, r in [(2, 9), (3, 10)]:
    for tri in (T, T1):
        rr = R[p][lift(tri)]
        assert np.array_equal(rr, np.minimum(sizes(10), r))
    h, g, nf = dual_chow(rr)
    assert h == uniform_h(r, 10)
    tet = R[p][lift(set(combinations((0, 1, 2, 5), 3)))]
    assert np.array_equal(tet, np.minimum(sizes(4), 3))
    print("control", p, "U", (r,10), "G", g, "flats", nf, flush=True)

groups = defaultdict(list)
diff_groups = defaultdict(list)
cut_tallies = Counter()
for k in range(3):
    for choice in combinations(range(5), k):
        label = "".join("ABCDE"[i] for i in choice) or "-"
        idx = lift(base | {extra[i] for i in choice})
        gs = {}
        for p in (2, 3):
            rr = R[p][idx]
            h, g, nf = dual_chow(rr)
            sg, sh = sturm(g), sturm(h)
            groups[p, g, sg, sh].append(label)
            gs[p] = g
            cuts = [sp.Rational(-2,3), sp.Rational(-1,10), sp.Rational(-1,150)]
            cut_tallies[p, tuple(int(sp.sign(sum(a*z**i for i,a in enumerate(g)))) for z in cuts)] += 1
            if sg[0] != sg[1]-sg[2]+sg[3] or sh[0] != sh[1]-sh[2]+sh[3]:
                print("DEFICIT", label, p, "G", g, sg, "H", h, sh, flush=True)
        a, b = R[2][idx], R[3][idx]
        changed = a != b
        profile = tuple(sorted(Counter(zip(map(int, sizes(15+k)[changed]),
                                           map(int, a[changed]), map(int, b[changed]))).items()))
        delta = tuple(Fraction(v-u, max(1, int(changed.sum()))) for u,v in zip(gs[2], gs[3]))
        diff_groups[profile, delta].append(label)
    print("finished all choices of size", k, flush=True)

print("Each Sturm tuple is (squarefree degree,V(-infinity),V(0-),zero indicator).")
for (p,g,sg,sh), labels in sorted(groups.items()):
    print("F", p, ",".join(labels), "G ascending", g, "Sturm G", sg, "Sturm H", sh)
for (profile,delta), labels in diff_groups.items():
    print("rank-change profile ((size,r2,r3),count)", profile, "G3-G2 per change",
          tuple(map(str,delta)), "choices", ",".join(labels))
print("signs at -2/3,-1/10,-1/150:", dict(cut_tallies))
```
