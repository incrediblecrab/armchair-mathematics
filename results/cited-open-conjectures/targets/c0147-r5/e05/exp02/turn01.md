```python
from collections import Counter
from itertools import product

# Exponents of q-integers [a]=(1-q^a)/(1-q), with cell coordinates starting at 1.
def cells(shape, k):
    out = {}
    for i, length in enumerate(shape, 1):
        for b in range(1, length + 1):
            arm = length - b
            leg = sum(w >= b for w in shape[i:])
            out[i, b] = (arm + k*(leg + 1), arm + 1 + k*leg)
    return out

def strip_terms(mu, k, signs):
    M = cells(mu, k)
    n = sum(mu)
    terms = []
    ranges = [range(lo, min(w, k) + 1)
              for w, lo in zip(mu, mu[1:] + (0,))]
    for nu in product(*ranges):
        j = n - sum(nu)
        if j not in signs:
            continue
        N = cells(nu, k)
        strip = M.keys() - N.keys()
        rows = {i for i, b in strip}
        cols = {b for i, b in strip}
        f = Counter(a for a, _ in M.values())
        f.subtract(a for a, _ in N.values())
        shift = 0
        for (i, b), (a, ap) in N.items():
            f[k*i - (b-1)] += 1
            shift += b-1
            if i in rows and b not in cols:  # b_nu(c)/b_mu(c) in psi
                m, mp = M[i, b]
                f[a] += 1
                f[ap] -= 1
                f[m] -= 1
                f[mp] += 1
        assert sum(f.values()) == n
        f.pop(1, None)
        terms.append((signs[j], shift, {a: v for a, v in f.items() if v}, nu, j))
    return terms

def mul_bracket(p, a):
    out, window = [], 0
    for i in range(len(p) + a - 1):
        if i < len(p):
            window += p[i]
        if i >= a:
            window -= p[i-a]
        out.append(window)
    return out

def div_bracket(p, a):
    # (1-q)p=(1-q^a)out, including an exact remainder check.
    out = []
    for i in range(len(p)):
        out.append(p[i] - (p[i-1] if i else 0) + (out[i-a] if i >= a else 0))
    assert len(out) >= a and not any(out[-(a-1):]), ("nonexact division", a)
    return out[:len(out)-a+1]

def evaluate(mu, k, signs, debug=False):
    terms = strip_terms(mu, k, signs)
    keys = sorted(set().union(*(f for _, _, f, _, _ in terms)))
    common = {a: min(f.get(a, 0) for _, _, f, _, _ in terms) for a in keys}
    P = []
    shifts = []
    for sign, shift, f, nu, j in terms:
        residual = [a for a in keys for _ in range(f.get(a, 0) - common[a])]
        if debug:
            shifts.append((j, nu, sign, shift, residual))
        p = [sign]
        for a in residual:
            p = mul_bracket(p, a)
        P.extend([0] * max(0, shift + len(p) - len(P)))
        for d, c in enumerate(p, shift):
            P[d] += c
    while P and not P[-1]:
        P.pop()
    if debug:
        print("common brackets", sorted((a, e) for a, e in common.items() if e))
        print("residual terms (j,nu,sign,q-shift,brackets)", shifts)
    for a, e in common.items():
        for _ in range(max(e, 0)):
            P = mul_bracket(P, a)
    for a, e in common.items():
        for _ in range(max(-e, 0)):
            P = div_bracket(P, a)
    D = sum(a-1 for a, _ in cells(mu, k).values())
    assert len(P) <= D+1
    P += [0]*(D+1-len(P))
    assert P == P[::-1]
    return P, dict(sorted(Counter(j for _, _, _, _, j in terms).items()))

def sweep(label, cases):
    counts = Counter()
    for parameter, mu, k, signs, debug in cases:
        P, strips = evaluate(mu, k, signs, debug)
        D = len(P)-1
        occupied = [i for i, c in enumerate(P) if c]
        neg = [(i, P[i]) for i in occupied if P[i] < 0]
        counts.update("+" if c > 0 else "-" if c < 0 else "0" for c in P)
        if neg:
            print("CANDIDATE", label, parameter, mu, k, "degree/value", neg[0])
        if occupied and len(occupied) != occupied[-1]-occupied[0]+1:
            print("INTERIOR ZERO", label, parameter)
        if debug or parameter in (2, 16, 18):
            print(label, parameter, "strip counts", strips, "D", D,
                  "support", (occupied[0], occupied[-1]) if occupied else None,
                  "central coefficient", P[D//2])
        if label == "A" and k == 3:
            assert strips == {2: 1, 3: 3}
            print("SEED exact coefficients d=0..floor(D/2):", P[:D//2+1])
    print(label, "scalar counts", dict(counts))

sweep("A", [(k, (k+2,k,k-1,1), k, {3:1, 2:-1}, k in (3,8))
            for k in (3,2,*range(4,17))])
sweep("B", [(h, (6,)+(3,)*h+(2,1), 3, {5:1, 6:-1}, h in (1,5))
            for h in range(1,19)])
sweep("C", [(4, (7,4,3,2,1), 4, {5:1, 4:-1, 3:1}, True)])
```
