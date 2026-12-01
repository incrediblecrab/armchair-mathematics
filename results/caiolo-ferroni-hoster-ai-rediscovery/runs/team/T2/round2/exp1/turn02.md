```python
from math import comb
from functools import cache
from fractions import Fraction

def flag_gamma(c):
    # Coefficients in the basis binom(n-c,j), indexed by the number
    # of exterior elements in the largest proper flat of a flag.
    allowed = list(range(c-1)) + [c]
    @cache
    def inside(a, j, mask):
        if not mask:
            return 1
        s = mask.bit_length()
        lower = mask ^ (1 << (s-1))
        total = 0
        for u in allowed:
            v = s-min(u,c-1)
            if u <= a and 0 <= v <= j:
                total += comb(a,u)*comb(j,v)*inside(u,v,lower)
        return total

    f = [[0]*7 for _ in range(64)]
    f[0][0] = 1
    for mask in range(1,64):
        s = mask.bit_length()
        lower = mask ^ (1 << (s-1))
        for a in allowed:
            j = s-min(a,c-1)
            if j >= 0:
                f[mask][j] += comb(c,a)*inside(a,j,lower)
    for i in range(6):
        for mask in range(64):
            if mask & (1<<i):
                for j in range(7):
                    f[mask][j] -= f[mask^(1<<i)][j]
    g = [[0]*7 for _ in range(4)]
    for S in range(32):
        if S & (S<<1) == 0:
            for j in range(7):
                g[S.bit_count()][j] += f[63^S][j]
    return g

def val(q,n,c):
    return sum(a*comb(n-c,j) for j,a in enumerate(q))

def gamma_at(A,n,c):
    return tuple(val(q,n,c) for q in A)

def disc(g):
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

G = {c:flag_gamma(c) for c in range(3,7)}
A = G[3]
assert gamma_at(A,12,3) == (336,25748,123437,37317)
example = tuple(x-y-z for x,y,z in zip(*[gamma_at(A,k,3) for k in (12,8,9)]))
assert example == (321,24396,116108,34862)
best = None
for c,A in G.items():
    for n in range(12,19):
        B = comb(n-c,7-c)
        base = gamma_at(A,n,c)
        for h in range(8,n):
            U = gamma_at(A,h,c)
            for k in range(h+1,n):
                V = gamma_at(A,k,c)
                w,v = comb(h-c,7-c),comb(k-c,7-c)
                for m in range(1,(B-v)//w+1):
                    for l in range(1,(B-m*w)//v+1):
                        g = tuple(x-m*y-l*z for x,y,z in zip(base,U,V))
                        candidate = (disc(g),n,c,h,m,k,l,g)
                        if best is None or candidate < best:
                            best = candidate
print("independent flag calculation, assuming block loss G_c(h): minimum",best)

# For Q(n) = L(G_c(n)), strict increase of Q(n)/binom(n-c,7-c)
# is equivalent to D(n)=(n-6)Q(n+1)-(n+1-c)Q(n)>0.
# If q_j are Q's binomial coefficients, then
# D(n) = sum_j (j-(7-c))*q_j*binom(n+1-c,j).
for den in (5,8,10):
    print("separators -1, -1/"+str(den))
    for start in (8,12):
        print("base n =",start)
        for c,A in G.items():
            t = 7-c
            B = comb(start-c,t)
            rows = []
            for weights in [(0,0,0,1),(1,-1,1,-1),
                            (-den**3,den**2,-den,1),(1,0,0,0)]:
                q = [sum(w*a[j] for w,a in zip(weights,A)) for j in range(7)]
                coeff = [sum((j-t)*q[j]*comb(start+1-c,j-i) for j in range(i,7))
                         for i in range(7)]
                for n in (start,start+1,start+7,start+43):
                    assert sum(b*comb(n-start,i) for i,b in enumerate(coeff)) == (
                        (n-6)*val(q,n+1,c)-(n+1-c)*val(q,n,c))
                initial = min([Fraction(val(q,start,c),B)] +
                              [Fraction(val(q,start,c),B) -
                               Fraction(val(q,h,c),comb(h-c,t)) for h in range(8,start)])
                rows.append((str(initial),min(coeff)))
            print(c,rows)
```
