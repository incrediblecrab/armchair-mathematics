```python
from itertools import product
from sympy import ZZ, Symbol
from sympy.polys.fields import field

F, t, u, A = field("t,u,A", ZZ)
one, zero = F.one, F.zero
order = sorted(range(8), key=lambda v: (v.bit_count(), v))

def below(p, v):
    return (p & v) == p

def bits(v):
    return [(v >> i) & 1 for i in range(3)]

def geometry(a):
    # A represents t^a when a=None. The first exponent is a+2-e_1.
    scale = A if a is None else t**a
    legal, powers = [], {}
    for v in order:
        x, y, z = bits(v)
        tail = [2+x-y, 1+y-z, z]
        powers[v] = [scale*t**(2-x)] + [t**h for h in tail]
        rows = [(4 if a is None else a)+2-x] + tail
        if rows == sorted(rows, reverse=True):
            legal.append(v)
    return scale, legal, powers

def operator_weights(i):
    # Expand in x_j/x_h for h<j. Any repeated simple root is outside the cube.
    terms = {0: one}
    for j in range(4):
        if j == i:
            continue
        lo, hi = sorted((i,j))
        root = (1 << hi) - (1 << lo)
        const, higher = (u, u-1) if i < j else (one, 1-u)
        nxt = {v: c*const for v,c in terms.items()}
        for v,c in terms.items():
            if not (v & root):
                w = v | root
                nxt[w] = nxt.get(w,zero) + c*higher
        terms = nxt
    return terms

weights = [operator_weights(i) for i in range(4)]

def at_zero(f):
    return F.from_expr(f.as_expr().subs(Symbol("u"),0))

def compute(a):
    scale, legal, powers = geometry(a)
    D = {(p,v): sum((powers[p][i]*weights[i].get(v ^ p,zero)
                      for i in range(4)), zero)
         for p in order for v in order if below(p,v)}
    M = {}
    for p in legal:
        M[p,p] = one
        for v in order:
            if v == p or not below(p,v):
                continue
            M[p,v] = sum((M[p,h]*D[h,v] for h in order
                          if h != v and below(p,h) and below(h,v)),zero)/(D[p,p]-D[v,v])
    L = {}
    for v in legal:
        L[v] = at_zero(M[0,v]) - sum((L[p]*M[p,v] for p in L if below(p,v)),zero)
    # C = [a]_t! * R(t,t^k,t^a)/(1-t)^3.
    R = L[7]*(1-u**3*scale*t)*(1-u**2*t**2)*(1-u*t)*(1-u*scale)/(1-scale)
    print("a =", a, "partition masks =", legal, "denominator =", R.denom, flush=True)
    print("R by u-degree (t,A coefficients):", flush=True)
    from sympy import Poly, factor
    print([(m[0],factor(c)) for m,c in Poly(R.numer.as_expr(),Symbol("u")).terms()],flush=True)
    return R

R1 = compute(1)
R = compute(None)
assert R.as_expr().subs(Symbol("A"),Symbol("t")).cancel() == R1.as_expr().cancel()
print("Generic specialization also agrees with the separate a=1 interval.")
```
