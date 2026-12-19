```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from importlib.metadata import distributions
from pathlib import Path
from shutil import which

print("Math executables:", {s: which(s) for s in ("gap", "sage", "magma", "julia", "Singular")})
for root in map(Path, ("/usr/share", "/usr/local/share", "/opt", "/usr/lib", "/usr/local/lib")):
    if root.is_dir():
        for pattern in ("*gap*", "*sage*", "*atlasrep*", "*ctbllib*", "GAP*/bin/gap",
                        "gap*/pkg/*ctbl*", "julia/artifacts/*/share/gap"):
            for p in root.glob(pattern):
                print("System math-data candidate:", p)
for dist in distributions():
    matches = [str(p) for p in (dist.files or ())
               if any(k in p.name.lower() for k in ("fi22", "fi23", "fi24", "ctospora", "ctbllib"))]
    if matches:
        print("Packaged data:", dist.metadata["Name"], matches[:20])

# Exact fallback for the Fi22 action: condition on fixing one transposition t.
# Its 693 distinct commuting neighbors are the isotropic points of PSU6(2).
# Compute the entire neighbor fixed-point distribution, not a random sample.
@cache
def partitions(n, top):
    if not n:
        return ((),)
    return tuple((i,) + tail for i in range(1, min(n, top) + 1)
                 for tail in partitions(n-i, i))

@cache
def centralizer(d, lam):
    b = 2**d
    value = Q(b**sum(sum(x >= j for x in lam)**2 for j in range(1, max(lam)+1)))
    for m in Counter(lam).values():
        for j in range(1, m+1):
            value *= 1 - Q((-1)**(d*j), b**j)
    assert value.denominator == 1
    return value.numerator

# Wall parameters for GU6(2): eigenvalue orbits under alpha -> alpha^(-2).
# State: dimension used, determinant exponent mod 3, isotropic eigenlines.
states = {(0, 0, 0): Q(1)}
for d in range(1, 7):
    M = 2**d - (-1)**d
    seen = set()
    for a in range(M):
        if a in seen:
            continue
        orb = []
        x = a
        while x not in seen:
            orb.append(x)
            seen.add(x)
            x = (-2*x) % M
        if len(orb) != d:
            continue
        e, rem = divmod(3*sum(orb), M)
        assert rem == 0
        nxt = defaultdict(Q, states)
        for k in range(1, 6//d + 1):
            for lam in partitions(k, k):
                fixed = 0
                if d == 1:
                    # On the eigenspace, blocks of size >1 give the radical;
                    # size-1 blocks give a nondegenerate Hermitian quotient.
                    m = lam.count(1)
                    r = len(lam)-m
                    isotropic_vectors = 4**r * ((4**m + (-2)**m)//2)
                    fixed, rem = divmod(isotropic_vectors-1, 3)
                    assert rem == 0
                c = centralizer(d, lam)
                for (n, det, f), w in states.items():
                    if n+d*k <= 6:
                        nxt[n+d*k, (det+e*k)%3, f+fixed] += w/c
        states = nxt

assert all(sum(w for (n,j,f),w in states.items() if n==6 and j==s)==Q(1,3)
           for s in range(3))
# Condition on determinant 1. Quotienting SU by scalars changes no line counts.
dist = {f: 3*w for (n,j,f),w in states.items() if (n,j)==(6,0)}
assert max(dist)==693 and sum(f*w for f,w in dist.items())==1
assert sum(f*f*w for f,w in dist.items())==3
print("PSU6(2) neighbor fixed-point probabilities:", sorted(dist.items()))
# If F is the total fixed-point count, transitivity gives
# delta(Fi22) = E_{h in H}[1 - 1/F(h)]. Here F(h) >= 1 + f(h).
bound = sum(w*Q(f,1+f) for f,w in dist.items())
print("Fi22 exact lower bound:", bound, "minus target:", bound-Q(89,325))
```
