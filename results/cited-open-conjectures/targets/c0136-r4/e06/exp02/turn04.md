```python
from functools import cache
from math import comb, factorial
from time import monotonic

# Test the first two-power case coefficientwise, without enumerating trees.
# In a jet polynomial put u_j = sum_i t_i x_i^j and D(u_j) = u_{j+1}.
# The coefficient of t_1 ... t_n is the labeled n-point polynomial.
# Thus a jet monomial with multiplicities c_j has labeled coefficient
# equal to its ordinary coefficient times prod_j c_j!.
p = 5
Nmax = 50
nmax = 11
width = 4
mask = (1 << width) - 1
assert nmax <= mask

def vp(x):
    assert x
    a = 0
    while x % p == 0:
        a += 1
        x //= p
    return a

v = [0] + [vp(j) for j in range(1, Nmax+1)]
f = [0]
for j in range(1, Nmax+1):
    f.append(f[-1] + v[j])

def digits(key):
    while key:
        off = ((key & -key).bit_length()-1)//width*width
        c = (key >> off) & mask
        yield off, c
        key -= c << off

def compact(poly, e):
    M = p**e
    out = {}
    for key, x in poly.items():
        x %= M
        if not x:
            continue
        cv = sum(f[c] for _,c in digits(key))
        if cv < e and x % (p**(e-cv)):
            out[key] = x
    return out

def deriv(poly, e):
    z = {}
    for key, x in poly.items():
        for off, c in digits(key):
            w = key + (mask << off)
            z[w] = z.get(w,0) + c*x
    return compact(z,e)

@cache
def splits(g,n):
    N = 2*g+n-1
    out = []
    for i in range(1,n):
        for h in range(g+1):
            I, J = (h,i), (g-h,n-i)
            if I <= J:
                b = comb(N-1,2*h+i-1)
                out.append((I,J,b,vp(b),I==J))
    return out

@cache
def rank(h,m):
    if not m:
        return 0 if not h else -10000
    return v[2*h+m]+max(rank(h-k,m-1)+f[k] for k in range(h+1))

@cache
def lower(g,n):
    # Lower bound on p-content of the *labeled*, factorial-scaled polynomial.
    N = 2*g+n-1
    q = 2*g//(p-1)
    raw = max(rank(g-k,n-1)+f[k] for k in range(g+1))
    L = max(0, f[N]-min(raw,q+f[q]))
    if n==1:
        return f[2*g]-f[g]
    terms = [v[N-1]+lower(g-1,n)] if g else []
    terms.extend(bv+lower(*I)+lower(*J) for I,J,b,bv,same in splits(g,n))
    return max(L,min(terms))

@cache
def jet(g,n,e):
    # Polarization gives A_{g,n} = 12^g (2g+n-1)! X^2 F_{g,n}.
    # The product rule polarizes to the sum over labeled bipartitions.
    if e <= lower(g,n):
        return {}
    M = p**e
    N = 2*g+n-1
    if n==1:
        return {1 << (width*3*g): (factorial(2*g)//(2**g*factorial(g))) % M}
    products = {}
    for I,J,b,bv,same in splits(g,n):
        l,r = lower(*I),lower(*J)
        if bv+l+r >= e:
            continue
        U = jet(*I,e-bv-r)
        if not U:
            continue
        V = jet(*J,e-bv-l)
        c = b*(pow(2,-1,M) if same else 1) % M
        for a,x in U.items():
            coef = c*x
            for z,y in V.items():
                key = a+z
                products[key] = products.get(key,0) + coef*y
    result = deriv(compact(products,e),e)
    if g and v[N-1]+lower(g-1,n)<e:
        precision = e-v[N-1]
        z = jet(g-1,n,precision)
        for _ in range(3):
            z = deriv(z,precision)
        for key,x in z.items():
            result[key] = result.get(key,0)+(N-1)*x
    return compact(result,e)

def at_two_weights(poly,a,b,M):
    # [U^a V^b] P(u_j=U+2^j V), restored to labeled multiplicities.
    ans = 0
    for key,x in poly.items():
        row = [x]+[0]*b
        for off,c in digits(key):
            y = pow(2,off//width,M)
            for _ in range(c):
                for i in range(b,0,-1):
                    row[i] = (row[i]+y*row[i-1]) % M
        ans += row[b]
    return ans*factorial(a)*factorial(b) % M

start = monotonic()
for q,a,b,known in [(4,2,3,34),(5,3,3,990),(6,3,4,1305)]:
    z = jet(2*q,q+1,2)
    val = at_two_weights(z,a,b,25)
    assert val == known%25, (q,val,known%25)
    print("control q, nonzero labeled H monomial orbits mod 25, evaluation:",
          q,len(z),val,flush=True)

q,g = 10,20
for m in range(q+1):
    n = m+1
    N = 2*g+m
    e = f[N]-q
    if e <= lower(g,n):
        print("m",m,"scale valuation",f[N],"labeled content at least",
              lower(g,n),"-> no excess",flush=True)
        continue
    z = jet(g,n,e)
    print("m",m,"scale valuation",f[N],"tested modulo",p**e,
          "nonzero labeled H monomial orbits",len(z),
          "elapsed seconds",round(monotonic()-start,1),flush=True)
    for key,x in list(z.items())[:5]:
        d = tuple(off//width for off,c in digits(key) for _ in range(c))
        c = x
        for _,k in digits(key):
            c *= factorial(k)
        assert sum(d)==3*g+n-1 and len(d)==n
        print("H coefficient degrees and labeled residue:",d,c%p**e,flush=True)
```
