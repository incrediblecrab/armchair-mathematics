```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, prod
from collections import Counter
import numpy as np
import sympy as sp

mu, lam = (5, 5, 5), (2,)*7 + (1,)
n = sum(mu)

def parts(n, cap):
    if not n:
        yield ()
    for h in range(min(n, cap), 0, -1):
        for tail in parts(n-h, h):
            yield (h,) + tail

@cache
def chi(beta, rho):
    if not rho:
        return int(not beta)
    h, tail = rho[0], rho[1:]
    beads = tuple(x + len(beta)-1-i for i, x in enumerate(beta))
    ans = 0
    for i, x in enumerate(beads):
        y = x-h
        if y < 0 or y in beads:
            continue
        moved = sorted(beads[:i]+beads[i+1:]+(y,), reverse=True)
        shape = tuple(v for j, b in enumerate(moved) if (v := b-len(moved)+1+j))
        ans += (-1)**sum(y < b < x for b in beads) * chi(shape, tail)
    return ans

rho = list(parts(n, n))
upper = [v for v in rho if all(sum(v[:j]) >= sum(mu[:j]) for j in range(1,len(mu)+1))]
assert upper[-1] == mu and lam not in upper
z = [prod(i**m * factorial(m) for i,m in Counter(v).items()) for v in rho]
X = np.array([[chi(v,w) for w in rho] for v in upper+[lam]], dtype=np.int64)
cells = [(h-j-1, 1+sum(v>j for v in mu[i+1:]))
         for i,h in enumerate(mu) for j in range(h)]
B, T = map(sum, zip(*cells))
K = B+1
width = B + K*T + 1
N = 1 << (width-1).bit_length()
bound = 2**n * factorial(n)**2

def vp(x, e, p):
    y = np.ones_like(x)
    while e:
        if e & 1:
            y = y*x % p
        x = x*x % p
        e //= 2
    return y

def recover(p):
    g = int(sp.primitive_root(p))
    root = pow(g, (p-1)//N, p)
    roots = np.array([pow(root,j,p) for j in range(N)], dtype=np.int64)
    Q = g*roots % p
    qp = [np.ones_like(Q)]
    for _ in range(max(K*n, max(a+K*i for a,i in cells))):
        qp.append(qp[-1]*Q % p)
    assert all(np.all(qp[j] != 1) for j in range(1,n+1))
    w = [None]+[(1-qp[K*j])*vp((1-qp[j])%p,p-2,p)%p for j in range(1,n+1)]
    weights = np.empty((N,len(rho)), dtype=np.int64)
    for j,v in enumerate(rho):
        col = np.full(N, pow(z[j],-1,p), dtype=np.int64)
        for h in v:
            col = col*w[h] % p
        weights[:,j] = col
    # Inverse Schur Gram from (2.1), restricted to the dominance upper set.
    # Elimination imposes zero upper Schur coefficients except the monic one.
    assert len(rho)*p*int(np.max(np.abs(X))) < 2**63
    U = X[:-1].T.copy()
    A = ((weights[:,None,:]*X[None,:,:] % p) @ U) % p
    m = len(upper)
    for j in range(m-1):
        pivot = A[:,j,j]
        assert np.all(pivot)
        f = A[:,j+1:,j]*vp(pivot,p-2,p)[:,None] % p
        A[:,j+1:,j+1:] = (A[:,j+1:,j+1:] - f[:,:,None]*A[:,None,j,j+1:]) % p
    assert np.all(A[:,m-1,m-1])
    val = A[:,m,m-1]*vp(A[:,m-1,m-1],p-2,p) % p
    for a,i in cells:
        val = val*(1-qp[a+K*i]) % p
    idx = np.arange(N,dtype=np.int64)
    assert N*p*p < 2**63
    co = roots[(-idx[:,None]*idx)%N] @ val % p
    co = co*pow(N,-1,p) % p
    co = co*np.array([pow(g,-j,p) for j in range(N)],dtype=np.int64) % p
    assert not np.any(co[width:])
    return list(map(int,co[:width]))

M, lift, primes = 1, [0]*width, []
u = 5000
while M <= 2*bound:
    u = int(sp.nextprime(u))
    p = 2*N*u+1
    if not sp.isprime(p):
        continue
    v = recover(p)
    inv = pow(M,-1,p)
    lift = [b + M*((a-b)*inv % p) for a,b in zip(v,lift)]
    M *= p
    primes.append(p)
lift = [b if 2*b <= M else b-M for b in lift]
F = {(d%K,d//K):b for d,b in enumerate(lift) if b}
assert max(map(abs,F.values())) <= bound
assert all(F.get((B-a,T-i),0) == (-1)**n*b for (a,i),b in F.items())
print("upper size, primes, CRT modulus, F terms, max|F_ai|:",
      len(upper), primes, M, len(F), max(map(abs,F.values())))

def strip(H, h):
    W, S = dict(H), {}
    for i in range(max(i for a,i in W),0,-1):
        for (a,j), b in list(W.items()):
            if j != i or not b:
                continue
            S[a,i-1] = -b
            del W[a,i]
            W[a+h,i-1] = W.get((a+h,i-1),0)+b
    assert not any(W.values()), ("nonzero remainder", h)
    return S

R = F
for h in (1,2,3):
    R = strip(R,h)
print("zero remainders for 1,2,3; R bidegree, terms, max|R_ai|:",
      tuple(map(max,zip(*R))), len(R), max(map(abs,R.values())))
q,t = sp.symbols("q t")
Rp = sp.Poly.from_dict(R,(q,t),domain=sp.ZZ)
unit, factors = sp.factor_list(Rp)
print("R unit and factors:", unit,
      [(str(v.as_expr()) if len(v.terms()) <= 60 else
        ("terms",len(v.terms()),"bidegree",v.degree_list()),m) for v,m in factors])

def specialize(H,k,power):
    f = [0]*(1+max(a+k*i for a,i in H))
    for (a,i),b in H.items():
        f[a+k*i] += b
    for _ in range(power):
        f = list(accumulate(f))
        assert f[-1] == 0, ("division failed",k,power)
        f.pop()
    return f

def mul_bracket(f,h):
    a = [0]+list(accumulate(f))
    return [a[min(i+1,len(f))]-a[max(0,i-h+1)] for i in range(len(f)+h-1)]

def diff1(f):
    for _ in range(len(f)):
        yield f[0]
        f = [y-x for x,y in zip(f,f[1:])]

def certify(H,power,start):
    b = max(a for a,i in H)
    top = max(i for a,i in H)
    order = power-1
    pol = {k:specialize(H,k,power) for k in range(start,b+order+3)}
    def at(j,k,r):
        f = pol[k]
        d = j*k+r
        return f[d] if d < len(f) else 0
    def tally(x,where):
        nonlocal minimum,maximum
        tally_by_sign[(x>0)-(x<0)] += 1
        if minimum is None or x<minimum[0]:
            minimum = (x,where)
        maximum = max(maximum,x)
    tally_by_sign, minimum, maximum = Counter(), None, 0
    for j in range(top+1):
        for r in range(b+1):
            values = [at(j,b+1+u,r) for u in range(order+1)]
            for h,x in enumerate(diff1(values)):
                tally(x,(j,r,h))
        rows = [list(diff1([at(j,b+2+u+v,b+1+v) for v in range(order+1-u)]))
                for u in range(order+1)]
        for v in range(order+1):
            for u,x in enumerate(diff1([row[v] for row in rows[:order+1-v]])):
                tally(x,(j,"wedge",u,v))
    small = Counter((x>0)-(x<0) for k in range(start,b+1) for x in pol[k])
    print("power, finite k interval/sign counts, Newton sign counts/minimum/maximum:",
          power, (start,b), dict(small), dict(tally_by_sign), minimum, maximum)
    return pol, not (small[-1] or tally_by_sign[-1])

Gs, passed = certify(R,12,4)
for k in (4,5,6,12,24,25,37):
    f = specialize(F,k,15)
    g = Gs[k]
    for h in (k-1,k-2,k-3):
        g = mul_bracket(g,h)
    g = [0]*6+g
    assert all(x==y for x,y in __import__("itertools").zip_longest(f,g,fillvalue=0))
    ds = [d for d,x in enumerate(f) if x]
    d = (B+k*T-n)//2
    print("k, support endpoints, first, center degree/value, last, internal zeros, negatives:",
          k,(ds[0],ds[-1]),f[ds[0]],d,f[d],f[ds[-1]],ds[-1]-ds[0]+1-len(ds),sum(x<0 for x in f))
if not passed:
    _,full = certify(F,15,4)
    print("restored all-k certificate:", full)
else:
    print("quotient all-k certificate passed")
```
