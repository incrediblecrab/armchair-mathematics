```python
from math import comb, gcd
from collections import Counter
import sympy as sp

def one_line_gamma(n, m):
    r = n - 3
    def rk(i, j):
        return i+j-3 + min(3, min(2, m-i) + n-m-j)
    flats = sorted((rk(i,j), i, j)
                   for i in range(m+1) for j in range(n-m+1)
                   if (i == m or rk(i+1,j) > rk(i,j))
                   and (j == n-m or rk(i,j+1) > rk(i,j)))
    chains = {}
    for d,i,j in flats:
        f = {0: 1}
        for (u,v),(p,lower) in chains.items():
            if 0 < p < d and u <= i and v <= j:
                mult, bit = comb(i,u)*comb(j,v), 1 << (p-1)
                for mask,a in lower.items():
                    key = mask | bit
                    f[key] = f.get(key,0) + mult*a
        chains[i,j] = (d,f)
    D = r-1
    full = (1 << D)-1
    h = [chains[m,n-m][1].get(mask,0) for mask in range(full+1)]
    for k in range(D):
        for mask in range(full+1):
            if mask & (1 << k):
                h[mask] -= h[mask ^ (1 << k)]
    assert min(h) >= 0
    G = [0]*(1+D//2)
    for S in range(1 << (D-1)):
        if not (S & (S << 1)):
            G[S.bit_count()] += h[full ^ S]
    # At m=n-1 the apex is a dual loop. The lattice ignores the loop
    # and equals that of U_{n-3,n-1}, not a matroid with Mobius number zero.
    expected = comb(n-2,2) if m == n-1 else comb(n-1,3)-comb(m,3)
    assert G[0] == expected, (n,m,G,expected)
    return tuple(G)

def uniform_gamma(r,n):
    D = r-1
    H = [comb(n-1,D)] + [0]*D
    A = [1]
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for k,a in enumerate(A):
            for i in range(1,r-j):
                H[k+i] += w*a
        B = [0]*(j+1)
        for k,a in enumerate(A):
            B[k] += (k+1)*a
            if j>k:
                B[k+1] += (j-k)*a
        A = B
    G = []
    for k in range(D//2+1):
        a = H[k]
        G.append(a)
        for i in range(D-2*k+1):
            H[k+i] -= a*comb(D-2*k,i)
    assert not any(H)
    return tuple(G)

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    g = gcd(*a)
    return [v//g for v in a]

def sturm(a):
    seq = [primitive(list(a))]
    if len(seq[0]) <= 1:
        return seq
    seq.append(primitive([j*v for j,v in enumerate(seq[0]) if j]))
    while len(seq[-1]) > 1:
        A, B = seq[-2][:], seq[-1]
        while len(A) >= len(B):
            shift, b = len(A)-len(B), B[-1]
            c = A[-1] if b > 0 else -A[-1]
            A = [abs(b)*v for v in A]
            for j,v in enumerate(B):
                A[j+shift] -= c*v
            A = primitive(A)
        if not A:
            break
        seq.append([-v for v in A])
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

t = sp.Symbol("t")
def classify(G):
    a = primitive(list(G))
    if not a:
        return "zero-polynomial"
    z = 0
    while not a[0]:
        a.pop(0)
        z += 1
    seq = sturm(a)
    repeated = len(seq[-1]) > 1
    if repeated:
        p = sp.Poly.from_list(a[::-1], t, domain=sp.QQ).sqf_part()
        a = list(map(int,p.clear_denoms(convert=True)[1].all_coeffs()[::-1]))
        seq = sturm(a)
    vm = variations(p[-1] * (-1)**(len(p)-1) for p in seq)
    v0 = variations(p[0] for p in seq)
    vp = variations(p[-1] for p in seq)
    if vm-vp < len(a)-1:
        return "nonreal+positive" if v0>vp else "nonreal"
    if v0>vp:
        return "positive"
    return "negative-simple" if not repeated and not z else "nonpositive-other"

def histograms(n):
    def rec(m, budget, lines):
        yield lines
        for k in range(m,n):
            c = comb(k,2)
            if c > budget:
                break
            yield from rec(k,budget-c,lines+(k,))
    yield from rec(3,comb(n,2),())

for n in range(10,15):
    base = one_line_gamma(n,0)
    allG = {m:one_line_gamma(n,m) for m in range(3,n)}
    assert base == uniform_gamma(n-3,n)
    assert allG[n-1] == uniform_gamma(n-3,n-1)
    delta = {m:tuple(a-b for a,b in zip(g,base)) for m,g in allG.items()}
    raw, geom, mixed = Counter(), Counter(), Counter()
    survivors, rejected_examples = [], []
    for lines in histograms(n):
        G = tuple(b+sum(delta[m][j] for m in lines) for j,b in enumerate(base))
        typ = classify(G)
        raw[typ] += 1
        used = sum(comb(k-1,2) for k in lines)
        possible = all(used-comb(m-1,2) <= comb(n-m,2) for m in set(lines))
        if possible:
            geom[typ] += 1
            if len(set(lines)-{3}) >= 2:
                mixed[typ] += 1
            if typ != "negative-simple" or min(G) <= 0:
                survivors.append((lines,G,typ))
        elif typ != "negative-simple" and len(rejected_examples)<3:
            rejected_examples.append((lines,G,typ))
    print("n",n,"uniform",base,"deltas",delta)
    print("pair budget",dict(raw),"outside-pair admissible",dict(geom),
          "admissible with two distinct lengths >=4",dict(mixed))
    survivors.sort(key=lambda q: (len(set(q[0])-{3})<2,len(q[0]),q[0]))
    print("admissible exceptions:",len(survivors),survivors[:15],
          "examples of rejected exceptions:",rejected_examples,flush=True)
```
