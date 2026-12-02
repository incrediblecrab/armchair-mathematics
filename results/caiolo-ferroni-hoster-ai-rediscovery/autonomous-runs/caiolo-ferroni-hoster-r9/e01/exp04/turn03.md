```python
from math import comb, prod

def ranks(mask, r):
    return [i+1 for i in range(r-1) if mask >> i & 1]

def nested(R):
    return prod(comb(j,i) for i,j in zip(R,R[1:]))

def gamma(flags, r):
    h = flags[:]
    for i in range(r-1):
        for mask in range(len(h)):
            if mask >> i & 1:
                h[mask] -= h[mask ^ (1 << i)]
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += h[(len(h)-1) ^ S]
    return g

def baseline(sizes):
    e = [1] + [0]*7
    for a in sizes:
        for i in range(7,0,-1):
            e[i] += a*e[i-1]
    q = sizes.count(1)
    flags = []
    for mask in range(64):
        R = ranks(mask,7)
        k = R[-1] if R else 0
        count = e[k]*nested(R)
        for p in range(len(R)):
            T, U = R[:p], [r-1 for r in R[p:]]
            k = T[-1] if T else 0
            h = U[0]
            if h < max(1,k):
                continue
            # First union must contain a nonsingleton class to span v.
            choices = comb(7-k,h-k)*e[k] - comb(q,h)*comb(h,k)
            count += nested(T)*choices*prod(comb(7-i,j-i) for i,j in zip(U,U[1:]))
        flags.append(count)
    return gamma(flags,7), e[6]

df = []
for mask in range(64):
    T = ranks(mask & 31,7)
    k = T[-1] if T else 0
    df.append((comb(7,k)-7*comb(6,k))*nested(T) if mask & 32 else 0)
slope = gamma(df,7)
assert slope == [-1,-114,-720,-272]

def signs(g):
    d,c,b,a = g
    # Leading coefficient, G(-1), -512*G(-1/8), G(0).
    return (a,d-c+b-a,a-8*b+64*c-512*d,d)

# Deleting one of seven choices gives 7*b <= e6. Certify the
# entire interval in b by its two endpoints since each sign is affine.
# For fixed singleton count q, each endpoint is symmetric multi-affine
# in z_i=size_i-2 for the remaining classes. Forward differences give
# its coefficients in the elementary symmetric polynomials in the z_i.
for q in range(7):
    results = []
    for upper in (False,True):
        vals = []
        for j in range(8-q):
            g,e6 = baseline([1]*q + [3]*j + [2]*(7-q-j))
            vals.append(signs([7*a + (e6*t if upper else 0)
                               for a,t in zip(g,slope)]))
        coef = []
        while vals:
            coef.append(vals[0])
            vals = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vals,vals[1:])]
        if q == 0:
            assert coef.pop() == (0,0,0,0)
        results.append(tuple(map(min,zip(*coef))))
    print("q, componentwise minimum coefficients at b=0 and e6/7:",q,*results)

g,e6 = baseline([2]*7)
g = [a+35*t for a,t in zip(g,slope)]
print("m=2,s=3,b=35: gamma, sign forms:",g,signs(g))
print("all singleton unbalanced:",baseline([1]*7)[0])
f = []
for mask in range(32):
    T = ranks(mask,6)
    f.append(comb(7,T[-1] if T else 0)*nested(T))
g = gamma(f,6)
print("all singleton balanced U_{6,7}: gamma and discriminant:",g,g[1]**2-4*g[0]*g[2])
```
