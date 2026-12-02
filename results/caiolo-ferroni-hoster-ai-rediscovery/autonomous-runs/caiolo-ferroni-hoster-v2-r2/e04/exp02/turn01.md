```python
from functools import cache
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

R, q = ring("q", ZZ)
Z, O = R.zero, R.one
d1, d2, u, v = 11, 4, 1, 2
types = [(i, h-i) for h in range(5) for i in range(h+1)]

@cache
def gaussian(n, k, e):
    if k < 0 or k > n:
        return Z
    if k == 0 or k == n:
        return O
    return gaussian(n-1, k, e) + q**(e*(n-k))*gaussian(n-1, k-1, e)

def multiplicity(i, j, k, l):
    return gaussian(i, k, u)*gaussian(j, l, v)

@cache
def flags(i, j, mask):
    if not mask:
        return O
    h = mask.bit_length()
    rest = mask ^ (1 << (h-1))
    return sum((multiplicity(i,j,k,h-k)*flags(k,h-k,rest)
                for k in range(max(0,h-j), min(i,h)+1)), Z)

targets = [(15,), (14,13,11), (10,)]
def weight(mask, targets_k):
    return sum((-1)**((J ^ mask).bit_count()) for J in targets_k if (mask & J) == mask)

parts = {}
for i,j in types:
    h = i+j
    N = multiplicity(d1,d2,i,j)
    masks = range(1 << (h-1), 1 << h) if h else (0,)
    parts[i,j] = tuple(N*sum((weight(m,js)*flags(i,j,m ^ (1 << (h-1)) if h else 0)
                              for m in masks), Z) for js in targets)
a,b,c = (sum((p[k] for p in parts.values()), Z) for k in range(3))
D = b*b - 4*a*c

# Independent incidence inversion: C H* = A with A_gap=(-x)^gap,
# C_gap=(-1)^gap*(1+x+...+x^gap). Evaluate in Z[q] at three x.
def H_at(x):
    def C(g):
        return (-1)**g * sum(x**k for k in range(g+1))
    H = {}
    for i,j in reversed(types):
        gap = 5-i-j
        val = ((-x)**gap - C(gap))*O  # the unique top contributes C(gap)
        for (k,l), hw in H.items():
            if k >= i and l >= j:
                val -= C(k+l-i-j)*multiplicity(d1-i,d2-j,k-i,l-j)*hw
        H[i,j] = val
    return H[0,0]

assert (H_at(0), H_at(-1), H_at(1)) == (a, c, 16*a+4*b+c)
def leading(p):
    if not p:
        return None
    d = max(k[0] for k in p)
    return (d, int(p[(d,)]))

def evaluate(p, s):
    return sum(int(z)*s**k for (k,),z in p.items())

print("Leading (degree,coefficient) for a,b,c by largest rank-4 flat:")
for i in range(4,-1,-1):
    print((i,4-i), [leading(p) for p in parts[i,4-i]])
print("Flags omitting rank 4:", [leading(sum((p[k] for t,p in parts.items() if sum(t)<4), Z))
                                for k in range(3)])
print("Total leading (a,b,c,D):", [leading(p) for p in (a,b,c,D)])
for s in (2,3):
    print("q =", s, "(a,b,c,D) =", tuple(evaluate(p,s) for p in (a,b,c,D)))

for shift in (0,2):
    shifted = sum((z*(q+shift)**k for (k,),z in D.items()), Z)
    coeff = [int(shifted.get((k,),0)) for k in range(leading(shifted)[0]+1)]
    print("D(q+%d):" % shift, "degree", len(coeff)-1,
          "positive/zero/negative", tuple(sum((z>0)-(z<0)==s for z in coeff) for s in (1,0,-1)),
          "constant", coeff[0], "least nonzero coefficient", min(z for z in coeff if z))
```
