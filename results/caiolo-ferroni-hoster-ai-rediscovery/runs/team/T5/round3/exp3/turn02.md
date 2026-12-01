```python
from math import comb, factorial
from functools import cache
from collections import Counter

# Independent computation from Theorem 4.1, without interpolating in k.
# W[b,h] sums |mu(bottom,F)| over flats whose restriction has type (b,h).
@cache
def cycles(n,b):
    if n < 0 or not 0 <= b <= n:
        return 0
    if n == 0:
        return 1
    return cycles(n-1,b-1) + (n-1)*cycles(n-1,b)

@cache
def fixed(n,b,v,u):
    # Permutations with b cycles and exactly u fixed among v specified labels.
    return comb(v,u)*sum((-1)**i*comb(v-u,i)*cycles(n-u-i,b-u-i)
                         for i in range(v-u+1))

def compute(m):
    T = {(0,0): [1]}
    mu, gamma = {}, {}
    for n in range(1,15):
        for k in (range(n+1) if n > 1 else [1]):
            W = Counter({(n,k): 1})
            for b in range(1,n):
                for u in range(min(n-k,b)+1):
                    w = m**(n-b)*fixed(n,b,n-k,u)
                    if w:
                        W[b,b-u] += w
                for z in range(1,n-b+1):
                    # An unmarked singleton cannot be a zero set.
                    w = sum(comb(k,l)*comb(n-k,z-l)*mu[z,l]
                            for l in range(max(0,z-n+k),min(k,z)+1)
                            if (z,l) != (1,0))
                    if w:
                        W[b,b] += w*m**(n-z-b)*cycles(n-z,b)

            # Compute the top Mobius number from all proper flats.
            mu[n,k] = -sum((-1)**b*w for (b,h),w in W.items())
            W[0,0] = mu[n,k]
            chi = [0]*(n+1)
            for (b,h),w in W.items():
                chi[b] += (-1)**(n-b)*w
            expected = [1]
            for root in [(n-1)*(m-1)+k, *(1+i*m for i in range(n-1))]:
                expected = [v-root*u for v,u in zip([0]+expected,expected+[0])]
            assert chi == expected, (n,m,k,chi,expected)

            # T counts chains starting at the bottom, with the factor
            # |mu| (x+...+x^(j-1)) for every jump of rank j.
            a, tail = [0]*(n+1), [0]*(n+1)
            for (b,h),w in W.items():
                if b == n:
                    continue
                for i,v in enumerate(T[b,h]):
                    a[i] += w*v
                    for j in range(1,n-b):
                        tail[i+j] += w*v
            T[n,k] = tail
            H = [u+v for u,v in zip(a,tail)]
            assert H[-1] == 0 and H[:-1] == H[-2::-1]
            g = []
            for i in range((n-1)//2+1):
                g.append(H[i]-sum(c*comb(n-1-2*h,i-h) for h,c in enumerate(g)))
            gamma[n,k] = g
        if n > 1:
            for k in range(n+1):
                assert all(n*v == (n-k)*u+k*w for u,v,w in
                           zip(gamma[n,0],gamma[n,k],gamma[n,n]))
    return gamma

ms = [*range(2,17),32,64,256]
data = {m: compute(m) for m in ms}
assert data[2][9,0] == [16216200,1138717614,9074102496,12017921472,1439907840]
seps = {
    9: [(1,8),(1,2),(1,1)],
    10: [(1,12),(1,3),(1,1)],
    11: [(1,17),(1,5),(1,2),(2,1)],
    12: [(1,25),(1,6),(1,2),(1,1)],
    13: [(1,36),(1,9),(1,3),(1,1),(2,1)],
    14: [(1,50),(1,12),(1,4),(1,2),(1,1)],
}

def shifted(vals):
    # Convert values at y=0,...,d to ordinary integer coefficients in y.
    d = len(vals)-1
    out, fall = [0]*(d+1), [1]
    for i in range(d+1):
        for j,c in enumerate(fall):
            out[j] += (factorial(d)//factorial(i))*c*vals[0]
        vals = [v-u for u,v in zip(vals,vals[1:])]
        fall = [u-i*v for u,v in zip([0]+fall,fall+[0])]
    assert all(v % factorial(d) == 0 for v in out)
    return [v//factorial(d) for v in out]

for n,pts in seps.items():
    g = (n-1)//2
    checks = []
    for k in (0,n):
        for i,(p,q) in enumerate([(0,1),*pts,(1,0)]):
            def value(m):
                a = data[m][n,k]
                return (-1)**i*sum(c*(-p)**j*q**(g-j) for j,c in enumerate(a))
            C = shifted([value(m) for m in range(2,n+2)])
            assert all(value(m) == sum(c*(m-2)**h for h,c in enumerate(C)) for m in ms)
            checks.extend(C)
    assert min(checks) > 0
    print("rank",n,"strictly positive signed integer coefficients:",len(checks),
          "minimum:",min(checks),flush=True)
print("All full characteristic polynomials and direct-k gamma interpolation identities agree.")
```
