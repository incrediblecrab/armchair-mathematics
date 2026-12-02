```python
from collections import Counter, defaultdict
from math import comb
import sympy as S

word = "WWWBB" * (2-1) + "WWBBB"
p = len(word)
rot = [word[i:] + word[:i] for i in range(p)]
assert len(set(rot)) == p

def root(w, k):
    bits = w*k
    return tuple(a for i, b in enumerate(bits, 1)
                 if (a := len(bits)-i+int(b == "B")) > 0)

def beta(lam):
    return tuple(sorted([len(lam)] + [a-1 for a in lam if a>1], reverse=True))

def direct(k, depth):
    cycle = {root(w,k) for w in rot}
    assert {beta(v) for v in cycle} == cycle
    seen, layer = set(cycle), cycle
    sizes = [len(layer)]
    for _ in range(depth):
        children = set()
        for v in layer:
            for j,a in enumerate(v):
                if a < len(v)-1:
                    break
                if j and v[j-1] == a:
                    continue
                u = tuple(b+1 for b in v[:j]+v[j+1:]) + (1,)*(a-len(v)+1)
                assert beta(u) == v
                if u not in seen:
                    children.add(u)
        seen.update(children)
        layer = children
        sizes.append(len(layer))
    return sizes

def walk_counts(v, D):
    # At step t (starting with t=0), a surviving original row a has size a+t.
    # After playing it the new length is a+t, so the next original b is legal
    # precisely when b >= a-2. Newborn rows cannot participate at these depths.
    bottom = len(v)-1-2*(D-1)
    assert bottom > D
    mult = Counter(v)
    # Insert copies of a into a word of larger values: each block must follow
    # a+1, a+2, or the start when a >= len(v)-1. These slots suffice as well.
    dp = {(0,0,0): 1}
    for a in range(v[0],bottom-1,-1):
        nxt = defaultdict(int)
        for (u,z,d),n in dp.items():
            slots = u+z+int(a >= len(v)-1)
            for r in range(min(mult[a],D-d)+1):
                ways = comb(slots+r-1,r) if r else 1
                if ways:
                    nxt[r,u,d+r] += n*ways
        dp = nxt
    out = [0]*(D+1)
    for (_,_,d),n in dp.items():
        out[d] += n
    return out

D = 30
g = [sum(col) for col in zip(*(walk_counts(root(w, D+2), D) for w in rot))]
h = [g[0]] + [g[i]-g[i-1] for i in range(1,D+1)]
assert direct(3,8) == h[:9]
print("P, root:",word,root(word,1))
print("levels 0..30:",h)

# Reconstruct with Theorem 1.2's numerator bound, not a guessed recurrence.
x = S.symbols("x")
for q in range(1,p+1):
    b = S.symbols("b1:"+str(q+1))
    eq = [h[i]+sum(b[j-1]*h[i-j] for j in range(1,q+1))
          for i in range(2*p+1,D+1)]
    sol = S.linsolve(eq,b)
    if sol is S.EmptySet:
        continue
    (coeffs,) = sol
    Q = 1+sum(c*x**j for j,c in enumerate(coeffs,1))
    A = sum(c*x**j for j,c in enumerate(h))
    N = S.rem((Q*A).expand(),x**(D+1),x)
    print("N =",N,"; Q =",Q,"; gcd =",S.gcd(N,Q))
    print("mod 5 gcd =", S.gcd(S.Poly(N,x,modulus=5),S.Poly(Q,x,modulus=5)))
    break
```
