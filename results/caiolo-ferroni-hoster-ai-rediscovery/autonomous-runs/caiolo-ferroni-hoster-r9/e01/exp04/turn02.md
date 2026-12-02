```python
from math import comb, prod

def gamma_from_flags(f, rank):
    h = list(f)
    for i in range(rank-1):
        for mask in range(len(h)):
            if mask & (1 << i):
                h[mask] -= h[mask ^ (1 << i)]
    g = [0]*((rank-1)//2+1)
    for S in range(1 << (rank-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[(len(h)-1) ^ S]
    return g

def ranks(mask, r):
    return [i+1 for i in range(r-1) if mask & (1 << i)]

def lower_mult(R):
    return prod(comb(j,i) for i,j in zip(R,R[1:]))

def elementary(sizes):
    e = [1]
    for a in sizes:
        e = [x+y for x,y in zip(e+[0], [0]+[a*c for c in e])]
    return e

def baseline(sizes):
    # A union supported only on singleton classes does not span v:
    # it is already counted as a transversal, not as a second flat.
    unions = [[] for _ in range(6)]
    for mask in range(1,128):
        h = mask.bit_count()
        if h <= 5:
            A = [a for i,a in enumerate(sizes) if mask & (1 << i)]
            if max(A) > 1:
                unions[h].append(elementary(A))
    e = elementary(sizes)
    f = []
    for mask in range(64):
        R = ranks(mask,7)
        k = R[-1] if R else 0
        count = e[k]*lower_mult(R)
        for p in range(len(R)):
            T = R[:p]
            k = T[-1] if T else 0
            U = [r-1 for r in R[p:]]
            if U[0] < max(1,k):
                continue
            count += (lower_mult(T)*sum(a[k] for a in unions[U[0]])*
                      prod(comb(7-i,j-i) for i,j in zip(U,U[1:])))
        f.append(count)
    return gamma_from_flags(f,7), e[6]

delta_f = []
for mask in range(64):
    T = ranks(mask & 31,7)
    k = T[-1] if T else 0
    delta_f.append((comb(7,k)-7*comb(6,k))*lower_mult(T) if mask & 32 else 0)
slope = gamma_from_flags(delta_f,7)
assert slope == [-1,-114,-720,-272]

# Signs at -infinity, -1, -1/8, 0 certify three distinct negative roots.
def signs(g):
    d,c,b,a = g
    return (a, d-c+b-a, a-8*b+64*c-512*d, d)

# For q singleton classes and all other sizes 2+z_i, each baseline entry
# is symmetric and multi-affine in the z_i. Evaluating with j of them 1
# and the rest 0, then taking forward differences, recovers the monomial
# coefficient of each degree. No interpolation/extrapolation in b is needed:
# every attainable b satisfies 7*b <= e6, by deleting one of seven choices.
for q in (0,3,4):
    for upper in ((False,True) if q == 0 else (False,)):
        vals = []
        for j in range(8-q):
            sizes = [1]*q + [3]*j + [2]*(7-q-j)
            g,e6 = baseline(sizes)
            vals.append(signs([7*a + (e6*t if upper else 0)
                               for a,t in zip(g,slope)]))
        coef = []
        while vals:
            coef.append(vals[0])
            vals = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vals,vals[1:])]
        # Degree 7 is absent since proper transversals have size <=6.
        if q == 0:
            assert coef.pop() == (0,0,0,0)
        print("q, endpoint:", q, "e6/7" if upper else "0")
        print("constant sign forms (scaled by 7):", coef[0])
        print("minimum monomial coefficient in each sign form:", list(map(min,zip(*coef))))
        print("all monomial coefficients strictly positive:", all(min(row)>0 for row in coef))

g,e6 = baseline([1]*7)
print("all singleton, unbalanced (Boolean rank 7):", g, signs(g))
# At m=1,s=0 rank drops: a single 7-circuit, rank 6.
f = []
for mask in range(32):
    T = ranks(mask,6)
    f.append(comb(7,T[-1] if T else 0)*lower_mult(T))
g = gamma_from_flags(f,6)
print("all singleton, balanced U_{6,7}: gamma, quadratic discriminant:",
      g,g[1]**2-4*g[0]*g[2])
```
