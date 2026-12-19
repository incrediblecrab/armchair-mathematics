```python
from collections import Counter
from fractions import Fraction
from math import prod
import numpy as np

q = 4

def exactdiv(a, b):
    n, r = divmod(a, b)
    assert r == 0, (a, b)
    return n

def lines(d):
    return (q**d - 1) // (q - 1)

# Type (s,r,e): polar rank 2s, radical dimension r. If Q vanishes
# on the radical, e is the sign of the quotient; otherwise e=0.
def dim(t):
    s, r, e = t
    return 2*s + r

def extensions(t):
    # Extend a fixed form by one basis vector x. Choose B(x,-) and Q(x).
    s, r, e = t
    b = q**(2*s)
    E = Counter()
    if e:
        E[s, r+1, e] += b
        E[s, r+1, 0] += b*(q-1)
    else:
        E[s, r+1, 0] += b*q
    if r and e:
        E[s+1, r-1, e] += b*(q**r-1)*q
    elif r:
        # Nonzero restriction of B(x,-) to the radical: proportional
        # to sqrt(Q) gives each plane sign equally often.
        for sign in (1, -1):
            E[s+1, r-1, sign] += b*(q-1)*(q//2)
        if r > 1:
            E[s+1, r-1, 0] += b*(q**r-q)*q
    assert sum(E.values()) == q**(dim(t)+1)
    return E

zero = (0, 0, 1)
forms = {zero: 1}
subs = {zero: {zero: 1}}
for d in range(1, 9):
    prev = [t for t in forms if dim(t) == d-1]
    ext = {t: extensions(t) for t in prev}
    new = Counter()
    for t in prev:
        for u, count in ext[t].items():
            new[u] += forms[t]*count
    assert sum(new.values()) == q**(d*(d+1)//2)
    for u, count in new.items():
        chains = Counter()
        for t in prev:
            # Double-count pairs (form of type u, hyperplane of type t).
            h = exactdiv(lines(d)*forms[t]*ext[t][u], count)
            if h:
                for a, copies in subs[t].items():
                    chains[a] += h*copies
        subs[u] = {a: exactdiv(v, lines(d-dim(a))) for a, v in chains.items()}
        subs[u][u] = 1
    forms.update(new)

def GL(d):
    return prod(q**d - q**i for i in range(d))

def stabilizer_hist(m, sign):
    V = (m, 0, sign)
    H = exactdiv(GL(2*m), forms[V])
    # Witt extension: O(V) is transitive on embeddings of each
    # embeddable type t. The expected number of t-subspaces fixed
    # pointwise is therefore 1/|Aut(t)| = forms[t]/|GL(dim(t))|.
    remaining = {t: Fraction(forms[t], GL(dim(t))) for t in subs[V]}
    hist = Counter()
    for t in sorted(remaining, key=dim, reverse=True):
        p = remaining[t]  # probability that ker(h-I) has exactly type t
        count = exactdiv(H*p.numerator, p.denominator)
        assert count >= 0
        s, r, e = t
        f = (q**dim(t) + e*q**(s+r)) // 2  # trace-zero vectors, including 0
        if count:
            hist[f] += count
        for a, copies in subs[t].items():
            if a != t:
                remaining[a] -= copies*p
    assert sum(hist.values()) == H
    return H, hist

def direct_rank_two(sign):
    # Independent exhaustive enumeration of O_4^sign(4) by basis images.
    # Field encoding 2=w, 3=w+1, w^2=w+1.
    M = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]])
    v = np.arange(256)
    x = [(v >> (2*i)) & 3 for i in range(4)]
    Q = M[x[0],x[1]] ^ M[x[2],x[3]]
    if sign == -1:
        Q ^= M[x[0],x[0]] ^ M[2,M[x[1],x[1]]]
    B = Q[v[:,None] ^ v] ^ Q[:,None] ^ Q
    basis = [1,4,16,64]
    choices = [v[(v != 0) & (Q == Q[b])] for b in basis]
    matrices = []
    def visit(cols):
        j = len(cols)
        if j == 4:
            matrices.append(cols)
            return
        cand = choices[j]
        for i, c in enumerate(cols):
            cand = cand[B[c,cand] == B[basis[i],basis[j]]]
        for c in cand:
            visit(cols + (c,))
    visit(())
    matrices = np.array(matrices)
    scaled = np.array([sum(M[a,x[i]] << (2*i) for i in range(4)) for a in range(4)])
    test = v[Q < 2]  # precisely the elements of absolute trace zero in F4 are 0,1
    hist = Counter()
    for i in range(0, len(matrices), 256):
        block = matrices[i:i+256]
        image = np.zeros((len(block), len(test)), dtype=int)
        for j in range(4):
            image ^= scaled[(test >> (2*j)) & 3, block[:,j,None]]
        hist.update((image == test).sum(axis=1).tolist())
    return hist

for m in (2, 3, 4):
    G = q**(m*m)*prod(q**(2*i)-1 for i in range(1, m+1))
    for sign in (1, -1):
        H, hist = stabilizer_hist(m, sign)
        degree = q**m*(q**m + sign)//2
        assert degree*H == G and hist[degree] == 1
        if m == 2:
            assert direct_rank_two(sign) == hist
        delta = 1 - sum(Fraction(c, H*f) for f, c in hist.items())
        D = exactdiv(G*delta.numerator, delta.denominator)
        print(f"Sp_{2*m}(4) {'plus' if sign == 1 else 'minus'}: "
              f"degree={degree} H={H} G={G} D={D} delta={delta} "
              f"325D-89G={325*D-89*G}")
        if m == 2:
            print("  stabilizer histogram (fixed forms : elements):", dict(sorted(hist.items())))
        if (m, sign) == (2, 1):
            assert delta == Fraction(3263, 8160)
```
