```python
from itertools import permutations
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

N = 1 << 14
masks = np.arange(N, dtype=np.int32)
sizes = np.array([i.bit_count() for i in range(N)], dtype=np.int16)
z = sp.symbols("z")

def representatives(hist, swap):
    words = set(permutations(hist))
    def orbit(w):
        for v in (w, tuple(swap[i] for i in w)):
            for u in (v, v[::-1]):
                for i in range(7):
                    yield u[i:] + u[:i]
    reps = []
    while words:
        o = set(orbit(min(words)))
        assert o <= words
        reps.append(min(o))
        words.difference_update(o)
    return reps

def rank_and_flats(w):
    cols = [1 << i for i in range(7)] + [
        (1 << i) ^ (1 << ((i+1) % 7)) ^ (w[i] << 7) for i in range(7)]
    r = np.empty(N, dtype=np.int16)
    basis = [0]*10
    def visit(s, start, rank):
        r[s] = rank
        for i in range(start, 14):
            v = cols[i]
            while v and basis[v.bit_length()]:
                v ^= basis[v.bit_length()]
            p = v.bit_length()
            if v:
                basis[p] = v
            visit(s | (1 << i), i+1, rank + bool(v))
            if v:
                basis[p] = 0
    visit(0, 0, 0)
    assert r[-1] == 9

    # A rim choice D forces exactly the spokes in its mod-2 boundary.
    kernel = np.zeros(N, dtype=np.int16)
    for D in range(128):
        gain = 0
        for i in range(7):
            if D >> i & 1:
                gain ^= w[i]
        if gain == 0:
            boundary = D ^ (((D << 1) & 127) | (D >> 6))
            kernel[(D << 7) | boundary] = 1
    for i in range(14):
        a = kernel.reshape(-1, 2, 1 << i)
        a[:,1,:] += a[:,0,:]
    assert np.array_equal(kernel, 1 << (sizes - r))
    flat = np.ones(N, dtype=bool)
    for i in range(14):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (r[masks | bit] > r)
    mu = sum((-1)**int(k) for k in sizes[r == 9])
    return [masks[flat & (r == k)] for k in range(10)], mu

def polynomials(level):
    # F[k] stores the coefficients of F*(bottom,U) at each rank-k flat U.
    # flags[k] independently counts flags of every interior rank set below U.
    F = [np.ones((1,1), dtype=np.int64)]
    flags = [np.ones((1,1), dtype=np.int64)]
    for k in range(1,10):
        upper = level[k][:,None]
        f = np.zeros((len(upper), k+1), dtype=np.int64)
        counts = np.ones((len(upper), 1 << (k-1)), dtype=np.int64)
        bound = 0
        for q in range(k):
            d = k-q
            lower = level[q][None,:]
            inc = csr_matrix((upper & lower) == lower)
            bound += len(level[q]) * int(np.abs(F[q]).max()) * (d+1)
            assert bound < 2**62
            v = inc @ F[q]
            if d % 2 == 0:
                v = -v
            for j in range(d+1):
                f[:, j:j+q+1] += v
            if q:
                assert len(level[q])*int(flags[q].max()) < 2**62
                counts[:, 1 << (q-1):1 << q] = inc @ flags[q]
        F.append(f)
        flags.append(counts)

    h = [0]*10
    for q in range(10):
        d = 9-q
        for j, a in enumerate(F[q].tolist()):
            for i, t in enumerate(a):
                h[d+i] += (-1)**d * t
    assert h.pop() == 0 and h == h[::-1]
    g = []
    for i in range(5):
        g.append(h[i] - sum(g[j]*comb(8-2*j,i-j) for j in range(i)))

    beta = flags[9][0].tolist()
    saturated = beta[-1]
    for j in range(8):
        for s in range(256):
            if s & (1 << j):
                beta[s] -= beta[s ^ (1 << j)]
    assert min(beta) >= 0
    independent = [0]*5
    for s in range(128):
        if not (s & (s << 1)):
            independent[s.bit_count()] += beta[255 ^ s]
    flag_h = [0]*9
    for i, a in enumerate(independent):
        for j in range(9-2*i):
            flag_h[i+j] += a*comb(8-2*i,j)
    assert independent == g and flag_h == h
    return tuple(g), tuple(h), saturated

def variations(signs):
    signs = [s for s in signs if s]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    sf = p.exquo(p.gcd(p.diff()))
    seq = sf.sturm()
    vm = variations([sp.sign(t.LC())*(-1)**t.degree() for t in seq])
    v0 = variations([sp.sign(t.eval(0)) for t in seq])
    vp = variations([sp.sign(t.LC()) for t in seq])
    return p, (sf.degree(), vm, v0, vp)

rows = []
for family, (hist, swap, expected) in enumerate([
    ((0,0,1,1,2,2,3), (0,2,1,3), 27),
    ((0,0,0,1,1,2,3), (0,1,3,2), 18)], 1):
    reps = representatives(hist, swap)
    assert len(reps) == expected
    for w in reps:
        level, mu = rank_and_flats(w)
        g,h,sat = polynomials(level)
        assert g[0] == -mu and min(g) > 0
        p, v = sturm(g)
        word = ''.join(map(str,w))
        rows.append((family,word,g,h,p,v,sat))
        if v != (4,4,0,0) or word in (
                "0011223","0012123","0001123","0001213"):
            print("WORD", word, "G",g,"H*",h,"Sturm(deg,V-,V0,V+)",v,
                  "saturated flags",sat,flush=True)
    rr = [a for a in rows if a[0] == family]
    print("FAMILY",family,"orbits",len(rr),"distinct",len({a[2] for a in rr}),
          "Sturm",dict(Counter(a[5] for a in rr)),
          "coefficient ranges",[(min(a[2][i] for a in rr),max(a[2][i] for a in rr)) for i in range(5)],
          flush=True)

print("Distinct across both:", len({a[2] for a in rows}))
if all(a[5] == (4,4,0,0) for a in rows):
    intervals = [[ab for ab, mult in p.intervals(eps=sp.Rational(1,10**8))]
                 for p in {a[4] for a in rows}]
    cuts = []
    for i in range(3):
        L = max(s[i][1] for s in intervals)
        R = min(s[i+1][0] for s in intervals)
        if L >= R:
            print("No certified strict gap at",i,"bounds",L,R)
            break
        for d in range(1,100001):
            n = int(sp.ceiling(R*d))-1
            if n > L*d:
                cuts.append(sp.Rational(n,d))
                break
    if len(cuts) == 3:
        print("Common rational cuts (increasing):",cuts)
        for i,c in enumerate(cuts):
            n,d = map(int,c.as_numer_denom())
            signed = [(-1)**(i+1)*sum(t*n**j*d**(4-j) for j,t in enumerate(a[2]))
                      for a in rows]
            assert min(signed) > 0
            print("cut",c,"min sign-corrected d^4 G(c)",min(signed),
                  "attained by",[a[1] for a,t in zip(rows,signed) if t==min(signed)])
```
