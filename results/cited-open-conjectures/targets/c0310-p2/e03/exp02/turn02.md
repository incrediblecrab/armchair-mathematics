```python
from math import comb, factorial, prod
from time import monotonic
from ctypes.util import find_library

print("GMP available:", bool(find_library("gmp")), flush=True)

def exact(a, b):
    q, rem = divmod(a, b)
    assert rem == 0
    return q

def sample(N, v):
    # Consecutive determinant of order r and shift s, divided by
    # E(r,s) = product_{i=0}^{r-1} i! (s+i)!.
    cur = [comb((n+1)*v-1, n) for n in range(N, 3*N-1)]
    old = [1]*(len(cur)+2)
    for r in range(2, N+1):
        nxt = [exact((s+r)*x*z - (s+1)*y*y, (r-1)*w)
               for s, (x,y,z,w) in enumerate(
                   zip(cur, cur[1:], cur[2:], old[2:]), N)]
        old, cur = cur, nxt
    return cur[0]

def at_one(N):
    cur = [(n+1)**n for n in range(N, 3*N-1)]
    old = [1]*(len(cur)+2)
    for r in range(2, N+1):
        nxt = [exact(x*z-y*y, w)
               for x,y,z,w in zip(cur,cur[1:],cur[2:],old[2:])]
        old, cur = cur, nxt
    return cur[0]

def upper_half_from_samples(N, edge):
    D = N*(2*N-1)
    d, e = divmod(D, 2)
    # W(v) = (2v-1)^e U(v(v-1)). Pairing the h and n+1-h factors
    # gives U in Z[z], since (2v-1)^2 = 1+4z.
    vs = range(1, d+2)
    nodes = [v*(v-1) for v in vs]
    diff = [exact(edge*sample(N,v), (2*v-1)**e) for v in vs]
    newton = [diff[0]]
    for j in range(1, d+1):
        diff = [exact(b-a, j*(2*i+j+1))
                for i,(a,b) in enumerate(zip(diff,diff[1:]))]
        newton.append(diff[0])
    u = [newton[-1]]
    for j in range(d-1, -1, -1):
        s = nodes[j]
        u = [newton[j]-s*u[0]] + [x-s*y for x,y in zip(u,u[1:])] + [u[-1]]

    # Check an unused binomial determinant.
    v = d+2
    z = v*(v-1)
    val = 0
    for x in reversed(u):
        val = val*z+x
    assert (2*v-1)**e * val == edge*sample(N,v)

    # H(t,1) = (1+t)^e sum_j u[j] t^j (1-t)^(2(d-j)).
    # Each partial polynomial is palindromic; store only its low half.
    c = [u[0]]
    for x in u[1:]:
        pad = [0,0] + c + [c[-2] if len(c)>1 else 0]
        c = [a-2*b+h for a,b,h in zip(pad,pad[1:],pad[2:])]
        c[-1] += x
    if e:
        c = [a+b for a,b in zip(c,[0]+c)]
    assert len(c) == d+1 and c[0] == edge
    assert 2*sum(c) - (0 if e else c[-1]) == at_one(N)
    return c

def diagonal_half(N, d):
    p = [1]
    for i in range(N):
        n = N+2*i
        for h in range(1,n+1):
            b = n+1-h
            q = [b*p[0]] + [h*x+b*y for x,y in zip(p,p[1:])]
            if len(p) <= d:
                q.append(h*p[-1])
            p = q
    return p

def run(N):
    tic = monotonic()
    D = N*(2*N-1)
    edge = prod(factorial(i)*factorial(N+i) for i in range(N))
    c = upper_half_from_samples(N, edge)
    p = diagonal_half(N, D//2)
    assert p[0] == prod(factorial(N+2*i) for i in range(N))
    negative = next((k for k,x in enumerate(c) if x < 0), None)
    if negative is not None:
        print("NEGATIVE: N,D,k,coefficient", N,D,negative,c[negative],flush=True)
        return False

    # These are exact floors, not floating-point estimates.
    ks = (D//4, D//2)
    scaled = [10**6*c[k]*p[0]//(p[k]*edge) for k in ks]
    above_edge = sum(x*p[0] > edge*y for x,y in zip(c[1:],p[1:]))
    print("N,D",N,D,"strictly_positive_full",
          2*sum(x>0 for x in c) - int(D%2==0 and c[-1]>0),
          "interior_half_ratios_above_edge",above_edge,"of",D//2,
          "floor(10^6 R_k/R_edge)",scaled,
          "seconds",round(monotonic()-tic,2),flush=True)
    return True

start = monotonic()
for N in (*range(17,25), 26, 28, 30, 32, 36):
    before = monotonic()
    if not run(N):
        break
    elapsed = monotonic()-before
    if monotonic()-start + 3.3*elapsed > 265:
        break
```
