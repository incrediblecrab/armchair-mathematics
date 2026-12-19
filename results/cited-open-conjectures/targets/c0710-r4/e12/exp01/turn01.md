```python
from math import prod
from itertools import combinations
from sympy import factorint

S = (0, 1, 12, 22, 51, 53)
L = prod(S[1:])
E = tuple(-L // s for s in S[1:])
bad = sorted({2} | {int(p) for a, b in combinations(E, 2)
                      for p in factorint(abs(a-b))})
gens = [-1] + bad
print("L, odd-model roots, squareclass generators:", L, E, gens)

def reduce2(v, basis):
    for k in sorted(basis, reverse=True):
        if (v >> k) & 1:
            v ^= basis[k]
    return v

def insert(v, basis):
    v = reduce2(v, basis)
    if not v:
        return False
    basis[v.bit_length()-1] = v
    return True

def squareclass(n, p):
    assert n
    if not p:
        return int(n < 0)
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        neg = int(n % 4 == 3)
        return v | (neg << 1) | (int(((-1)**neg * n) % 8 == 5) << 2)
    return v | (int(pow(n % p, (p-1)//2, p) != 1) << 1)

global_rows = {}
for p in [0] + bad:
    width = 1 if not p else 3 if p == 2 else 2
    # |J(Q_v)/2J(Q_v)|: 4 at the real place, 64 at 2, 16 at odd p.
    target = 2 if not p else 6 if p == 2 else 4
    local, witnesses = {}, []

    def consider(vals, label):
        cs = [squareclass(v, p) for v in vals]
        if cs[0] ^ cs[1] ^ cs[2] ^ cs[3] ^ cs[4]:
            return
        word = sum(c << (i*width) for i, c in enumerate(cs[:4]))
        if insert(word, local):
            witnesses.append((label, word))

    for i, e in enumerate(E):
        vals = [e-r for r in E]
        vals[i] = prod(v for v in vals if v)
        consider(vals, ("T", i))

    def try_x(num, den=1):
        # den is a square, so the five numerators give the squareclasses.
        vals = [num-den*r for r in E]
        if all(vals):
            consider(vals, (num, den))

    try_x(0)
    if p and len(local) < target:
        for k in range(12):
            if len(local) == target:
                break
            for e in E:
                for j in range(1, max(p, 9)):
                    if j % p:
                        try_x(e + j*p**k)
                        try_x(e - j*p**k)
        if len(local) < target:
            for j in range(1, 2*max(p, 9)):
                if j % p:
                    try_x(j, p*p)

    assert len(local) <= target
    if len(local) == target:
        # Project the four independent global root coordinates to the
        # quotient by the *full* local Kummer image.
        cols = [reduce2(squareclass(g, p) << (width*i), local)
                for i in range(4) for g in gens]
        for j in range(4*width):
            insert(sum(((c >> j) & 1) << i for i,c in enumerate(cols)),
                   global_rows)
    print("place", p or "real", "local dimension", len(local), "/", target,
          "cumulative constraint rank", len(global_rows), "basis", witnesses)

ncols = 4*len(gens)
print("global columns, kernel dimension, Jacobian rank upper bound:",
      ncols, ncols-len(global_rows), ncols-len(global_rows)-4)

p = 19
leg = lambda n: 0 if n % p == 0 else (1 if pow(n % p, 9, p) == 1 else -1)
admissible = [(x, c, [(x+i) % p for i in S]) for x in range(p)
              for c in (1, -1) if all(leg(x+i) in (0,c) for i in S)]
print("admissible finite 19-adic translates:", admissible)
```
