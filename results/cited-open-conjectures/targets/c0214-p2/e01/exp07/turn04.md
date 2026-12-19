```python
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb

def H(a,t):
    return int(a == 0) if t == 0 else comb(t+a-1,a)

def marked_counts(r,n):
    # Complement the entries. Diagonals, starting at the northeast corner,
    # are interlacing partitions of lengths 1,2,...,r inside the width-n box.
    rows = {v[::-1]:1 for v in combinations_with_replacement(range(n+1),r)}
    for k in range(r,2,-1):
        shorter = {}
        for v,c in rows.items():
            for u in product(*(range(v[i+1],v[i]+1) for i in range(k-1))):
                shorter[u] = shorter.get(u,0)+c
        rows = shorter
    xy = [[0]*(n+1) for _ in range(n+1)]
    for (p,q),c in rows.items():
        for x in range(q,p+1):
            xy[x][p+q-x] += c
    return rows,xy

cases = 0
for r in range(3,9):
    for n in range(8):
        rows,xy = marked_counts(r,n)
        t = n+1
        mass = list(map(sum,xy))
        total = sum(mass)
        denominator = comb(2*r+n-1,n)
        for x,row in enumerate(xy):
            assert row == row[::-1]
            assert denominator*mass[x] == total*comb(r+x-1,x)*comb(r+n-x-1,n-x)
        for a in range(3,15):
            raw = sum(c*(H(a,t)-H(a,p)-(t-p)*H(a-1,x))
                      for (p,q),c in rows.items() for x in range(q,p+1))
            collapsed = total*H(a,t)-sum(m*(H(a,x)+F(t+1,2)*H(a-1,x))
                                         for x,m in enumerate(mass))
            assert raw == collapsed
            cases += 1
        if (r,n)==(3,3):
            print("r=3,t=4 joint (X,Y) counts:",xy,"marginal:",mass)
print("Direct interlacing counts verified both marginal identities and the full two-column count:",cases,"cases.")

def power(values):
    diffs = []
    while values:
        diffs.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    p = [F(diffs[-1])]
    for k in range(len(diffs)-2,-1,-1):
        q = [v/(k+1) for v in p]
        p = [diffs[k]-k*q[0],*(u-k*v for u,v in zip(q,q[1:])),q[-1]]
    return p

# L=-log(1-z), L_b=log((1-b*z)/(1-z)), b~Beta(r,r).
# Verify in ordinary powers of t,z the two separate coefficientwise bounds:
# E[(1+(t+1)z/2) exp((t-1)L_b)] <= E[(1+t*z/2) exp(t*L_b)] <= exp(t*L).
A = 24
for r in (3,4,7,19,64,1000):
    mom = [F(1)]
    for j in range(A):
        mom.append(mom[-1]*F(r+j,2*r+j))
    f = {-1:[F(1)]+[mom[j]-mom[j-1] for j in range(1,A+1)]}
    for t in range(A+2):
        f[t] = [sum((-1)**j*comb(t,j)*mom[j]*H(i-j,t)
                    for j in range(min(i,t)+1)) for i in range(A+1)]
    tested = 0
    for a in range(3,A+1):
        first,second = [],[]
        for t in range(a+2):
            middle = f[t][a]+F(t,2)*f[t][a-1]
            loss = f[t-1][a]+F(t+1,2)*f[t-1][a-1]
            first.append(H(a,t)-middle)
            second.append(middle-loss)
        p,q = power(first[:-1]),power(second[:-1])
        for v,extra in ((p,first[-1]),(q,second[-1])):
            assert sum(c*(a+1)**i for i,c in enumerate(v)) == extra
            assert min(v) >= 0
        tested += len(p)+len(q)
    print("r",r,": both bounds coefficientwise exact through a=24;",tested,"coefficients")
```
