```python
from itertools import product, permutations, combinations
from math import comb
from pathlib import Path
from importlib.util import find_spec
from shutil import which
import numpy as np

print("Offline group tools:", {s: which(s) for s in ("gap", "sage", "magma")})
print("Python bindings:", {s: bool(find_spec(s)) for s in ("libgap", "sage", "gappy")})
for p in ("/usr/share/gap", "/usr/local/share/gap", "/opt/homebrew/share/gap",
          "/usr/lib/gap", "/usr/local/lib/gap"):
    if Path(p).is_dir():
        print("Offline GAP installation:", p)

# The 26-dimensional short-root ideal of the adjoint F4 module in characteristic 2.
def add(x, y, k=1):
    return tuple(a+k*b for a,b in zip(x,y))
def neg(x):
    return tuple(-a for a in x)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
short = sorted(set(permutations((2,0,0,0))) |
               set(permutations((-2,0,0,0))) | set(product((-1,1), repeat=4)))
long = sorted({x for a,b in product((-2,2), repeat=2)
               for x in permutations((a,b,0,0))})
roots = set(short+long)
idx = {r:i for i,r in enumerate(short)}
S = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
I = tuple(1 << i for i in range(26))
def op(g,v):
    z = 0
    while v:
        t = v & -v
        z ^= g[t.bit_length()-1]
        v ^= t
    return z
def mul(g,h):
    return tuple(op(g,v) for v in h)
def rootop(r):
    M = list(I)
    for i,s in enumerate(short):
        if s == neg(r):
            # For short r, the long simple coroot coefficients vanish mod 2.
            # r = n1*a1+n2*a2+n3*a3+n4*a4, with n4=r[0].
            n4 = r[0]
            n1 = (r[1]+n4)//2
            n2 = (r[2]+n4)//2+n1
            n3 = (r[3]+n4)//2+n2
            M[i] ^= (1<<idx[r]) ^ ((n3%2)<<24) ^ ((n4%2)<<25)
        elif s != r:
            p = 0
            while add(s,r,-p-1) in roots:
                p += 1
            k = 1
            while (t := add(s,r,k)) in roots:
                if comb(p+k,k) % 2:
                    M[i] ^= 1<<idx[t]
                k += 1
    for j in (2,3):
        if (2*dot(r,S[j])//dot(S[j],S[j])) % 2:
            M[24+j-2] ^= 1<<idx[r]
    M = tuple(M)
    assert mul(M,M) == I
    return M

X = [rootop(s) for s in S]
N = [mul(x,mul(rootop(neg(s)),x)) for x,s in zip(X,S)]
A,b = S[1:3]
C,D = add(A,b),add(A,b,2)
u = [X[1],X[2],rootop(C),rootop(D)]
assert u[2] == mul(N[1],mul(u[1],N[1]))
assert u[3] == mul(N[2],mul(u[0],N[2]))
def groupword(mats, word):
    g = I
    for i in word:
        g = mul(g,mats[i])
    return g
fixedU = []
for inds in product(range(2), repeat=4):
    w = [i for i in range(4) if inds[i]]
    g = groupword(u,w)
    if g == groupword(u,[i^1 for i in w]):
        fixedU.append((w,g))
assert len(fixedU) == 4
z = next(g for _,g in fixedU if mul(g,g) != I)
print("Ree-fixed B2 root words:", [w for w,_ in fixedU])
s = mul(N[0],N[3])
t = mul(N[1],N[2])
t = mul(t,t)
a = mul(X[0],X[3])
gens = [a,z,s,t]
top = 1<<idx[(2,0,0,0)]
def orbit(seed, gs, apply):
    items, ids = [seed], {seed:0}
    moves = [[] for _ in gs]
    for v in items:
        for i,g in enumerate(gs):
            y = apply(g,v)
            if y not in ids:
                ids[y] = len(items)
                items.append(y)
            moves[i].append(ids[y])
    return items, ids, np.array(moves, dtype=np.int16)
points, pi, pm = orbit(top,gens,op)
line, _, _ = orbit(top,[a,s],op)
print("Point orbit:", len(points), "line size:", len(line))
assert len(points)==1755 and len(line)==3
base = tuple(sorted(pi[x] for x in line))
lines, li, lm = orbit(base,pm,lambda g,L: tuple(sorted(int(g[i]) for i in L)))
assert len(lines)==2925
print("Line orbit:", len(lines), "point valencies:",
      np.unique(np.bincount(np.array(lines).ravel())).tolist())
# Check whether the matrix-generator data persist for the next exact calculation;
# also print them so no persistence is required to reproduce the experiment.
print("top =",top)
for g in gens:
    print("generator =", ",".join(format(x,"x") for x in g))
print("canonical line permutations: BFS from", base, "in generator order a,z,s,t")
```
