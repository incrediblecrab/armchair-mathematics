```python
from functools import cache
from math import comb, factorial

# Independent computation from the last step of a chain in Theorem 4.1.
def add_chain(out, lower, gap, weight):
    for i, a in enumerate(lower):
        for h in range(1, gap):
            out[i+h] += weight*a

@cache
def lower_H(a, b, m):
    # B_a times b full m-point lines.
    n = a+2*b
    if n == 0:
        return (1,)
    out = [(m-1)**b] + [0]*(n-1)
    for i in range(a+1):
        for c in range(b+1):
            for j in range(b-c+1):
                gap = n-i-j-2*c
                if gap < 2:
                    continue
                count = comb(a,i)*comb(b,c)*comb(b-c,j)*m**j
                mu = (m-1)**(b-c-j)
                add_chain(out, lower_H(i+j,c,m), gap, count*mu)
    assert out == out[::-1]
    return tuple(out)

def mu_to_top(a,b,d,m):
    # Truncate B_a x L_m^b to rank d; extract [s^(d-1)]
    # from (1+s)^(a+b-1)(1+(m-1)s)^b.
    return sum(comb(a+b-1,d-1-i)*comb(b,i)*(m-1)**i
               for i in range(min(b,d-1)+1) if d-1-i <= a+b-1)

def diagonal(k,r,t):
    m = 2+t
    out = [mu_to_top(0,k,r,m)] + [0]*(r-1)
    for c in range(k+1):
        for a in range(k-c+1):
            d = r-2*c-a
            if d >= 2:
                mult = comb(k,c)*comb(k-c,a)*m**a
                mu = mu_to_top(a,k-c-a,d,m)
                add_chain(out,lower_H(a,c,m),d,mult*mu)
    assert out == out[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(out[i])
        for h in range(r-2*i):
            out[i+h] -= g[-1]*comb(r-1-2*i,h)
    assert not any(out)
    return g

def mixed_rows(k,r):
    # Recover the coefficient of t^j on the diagonal, divided by binom(k,j).
    D = [diagonal(k,r,t) for t in range(k+1)]
    fall = [1]
    C = [[0]*len(D[0]) for _ in range(k+1)]
    for q in range(k+1):
        for j,h in enumerate(fall):
            w = h*(factorial(k)//factorial(q))
            for s,x in enumerate(D[0]):
                C[j][s] += w*x
        fall = [u-q*v for u,v in zip([0]+fall,fall+[0])]
        D = [[b-a for a,b in zip(u,v)] for u,v in zip(D,D[1:])]
    for j,c in enumerate(C):
        den = factorial(k)*comb(k,j)
        assert not any(x%den for x in c)
        C[j] = [x//den for x in c]
    extra = [sum(comb(k,j)*(k+1)**j*C[j][s] for j in range(k+1))
             for s in range(len(C[0]))]
    assert extra == diagonal(k,r,k+1)
    return C

def bezout_minors(p,q):
    # (q(x)p(y)-p(x)q(y))/(x-y); diagonal value p*q' - p'*q.
    d = len(p)-1
    B = [[0]*d for _ in range(d)]
    for u in range(1,d+1):
        for v in range(u):
            h = q[u]*p[v]-p[u]*q[v]
            for i in range(v,u):
                B[i][u+v-1-i] += h
    old = 1
    minors = []
    for h in range(d):
        pivot = B[h][h]
        minors.append(pivot)
        if pivot <= 0:
            return minors
        for i in range(h+1,d):
            for j in range(h+1,d):
                num = B[i][j]*pivot-B[i][h]*B[h][j]
                assert num%old == 0
                B[i][j] = num//old
        old = pivot
    return minors

cut_exponents = {
    8:[-5,-1], 9:[-6,-2,1], 10:[-6,-3,-1], 11:[-7,-4,-2,1],
    12:[-8,-4,-2,0], 13:[-9,-5,-3,-1,2],
    14:[-9,-6,-3,-2,0], 15:[-10,-6,-4,-2,-1,2],
    16:[-11,-7,-4,-3,-1,1], 17:[-12,-7,-5,-3,-2,0,2],
    18:[-12,-8,-5,-4,-2,-1,1], 19:[-13,-8,-6,-4,-3,-1,0,3]
}
pairs = minors = nrows = 0
least = None
for k in range(5,11):
    for r in (2*k-2,2*k-1):
        C = mixed_rows(k,r)
        d = (r-1)//2
        nrows += len(C)
        P = [[a*(-1)**i for i,a in enumerate(c)] for c in C]
        for c,p in zip(C,P):
            assert c[0]>0 and c[-1]>0
            for i,e in enumerate(cut_exponents[r],1):
                a,b = 2**max(0,e),2**max(0,-e)
                assert (-1)**i*sum(x*a**j*b**(d-j) for j,x in enumerate(p))>0
        for i,p in enumerate(P):
            for j in range(i+1,k+1):
                ms = bezout_minors(p,P[j])
                if min(ms)<=0:
                    print("Nonpositive Bezout minor",k,r,i,j,ms,flush=True)
                    raise SystemExit
                pairs += 1
                minors += len(ms)
                least = min(least or (ms[0],k,r,i,j,1),
                            min((v,k,r,i,j,h) for h,v in enumerate(ms,1)))
        if k==5 or (k,r)==(10,19):
            print("Endpoint mixed rows",k,r,C[0],C[-1],flush=True)
print("Independently certified rows, positive-definite Bezout matrices, positive leading minors:",
      nrows,pairs,minors)
print("Smallest leading minor (value,k,r,i,j,order):",least)
```
