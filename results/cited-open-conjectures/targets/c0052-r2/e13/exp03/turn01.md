```python
from functools import cache, reduce
from itertools import combinations
from math import comb, gcd, prod
import sys
sys.set_int_max_str_digits(0)

# L=(y+z)/2, D=(y-z)/2. At prefix size p, F[k][l] multiplies
# x^(p+1-2k) L^(2k-2l) D^(2l). Keep l<=6; D substitutes to D/(1+uA).
@cache
def coef(n, a, b):
    # [t^n](1-t)^(-a)(1+t)^(-b)
    if n < 0:
        return 0
    if n == 0:
        return 1
    return ((a-b)*coef(n-1,a,b) + (a+b+n-2)*coef(n-2,a,b)) // n

def step(F, p, r):
    out = [[0]*7 for _ in range((p+r)//2+1)]
    for k, row in enumerate(F):
        e = p+1-2*k
        for l, value in enumerate(row):
            if not value:
                continue
            a, b = 2*(k-l), 2*l
            out[k][l] += value*coef(r,a,b)
            # w=uA=ux+u^2*(L^2/(1-w)^2-D^2/(1+w)^2).
            # Lagrange inversion about ux; j counts powers of u^2.
            for j in range(1, min(r,(e+r)//2)+1):
                q = r-j
                pref = comb(e+q-1,j-1)
                for v in range(min(j,6-l)+1):
                    aa, bb = a+2*(j-v), b+2*v
                    h = (e*coef(q,aa,bb) + a*coef(q-1,aa+1,bb)
                         - b*coef(q-1,aa,bb+1))
                    num = pref * (-1)**v * comb(j,v) * h
                    assert num % j == 0
                    out[k+j][l+v] += value*(num//j)
    # Independent check at x=y=z=1: ordinary ordered forest count.
    total = sum(row[0] for row in F)
    assert (p+2*r+1)*sum(row[0] for row in out) == (
        total*(p+1)*comb(p+2*r+1,r))
    return out

def mul(a,b):
    return tuple(sum(a[j]*b[k-j] for j in range(k+1)) for k in range(7))

# At s=q^2=4v, D^2=(1-sqrt(1-4v))/2, L^2=1-D^2.
one = (1,0,0,0,0,0,0)
ds = (0,1,1,2,5,14,42)
ls = tuple(a-b for a,b in zip(one,ds))
lp, dp = [one], [one]
for k in range(128):
    lp.append(mul(lp[-1],ls))
for l in range(6):
    dp.append(mul(dp[-1],ds))

@cache
def basis(d,l):
    return mul(lp[d-l],dp[l])

def cayley(row,d):
    vals = [0]*7
    for l in range(min(6,d)+1):
        for j,c in enumerate(basis(d,l)):
            vals[j] += row[l]*c
    assert all(v % (4**j) == 0 for j,v in enumerate(vals))
    return tuple(v//(4**j) for j,v in enumerate(vals))

def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0]*M[1][1]-M[0][1]*M[1][0]
    if n == 3:
        (a,b,c),(d,e,f),(g,h,i) = M
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in M[1:]])
               for j,x in enumerate(M[0]))

indices = {n:[I for h in range(1,n+1) for I in combinations(range(n),h)]
           for n in (3,4)}
counts, closest, rowcounts, firstbad = {}, {}, {}, []
def screen(F, order, a, b):
    N = 2*a+8*b
    for i in range((N+7)//8,N//3+1):
        d = N//2-i
        C = cayley(F[d],d)
        if not C[0]:
            assert not any(C)
            continue
        rowcounts[order,a] = rowcounts.get((order,a),0)+1
        g = reduce(gcd,C)
        c = [v//g for v in C]
        B = c[0]
        bp = [B**j for j in range(7)]
        # n[k]=B^k m_k: integer Newton sums, without rational arithmetic.
        n = [d//2]
        for k in range(1,7):
            n.append(-k*c[k]*bp[k-1] -
                     sum(c[j]*bp[j-1]*n[k-j] for j in range(1,k)))
        if (order,a,b,i) == ("2->8",16,1,12):
            print("example (order,a,b,i,d), [s^0..6]C:",
                  (order,a,b,i,d),C,flush=True)
        for tag,h,entries in (("H",4,n),("shift",3,n[1:]),
                              ("diff",3,[B*n[k+1]-n[k+2] for k in range(5)])):
            # Congruence by diag(1,B,B^2,...) plus a positive scalar.
            counter = counts.setdefault((order,tag),[0,0,0])
            for I in indices[h]:
                D = det([[entries[j+k] for k in I] for j in I])
                counter[(D>0)-(D<0)+1] += 1
                if D < 0 and not firstbad:
                    firstbad.append((order,a,b,i,tag,I,D,B,C))
                if len(I)==h and D>0:
                    den = prod(entries[2*j] for j in I)
                    key = order,tag
                    if den>0 and (key not in closest or
                                  D*closest[key][1] < closest[key][0]*den):
                        closest[key] = (D,den,(a,b,i))

start = [[1,0,0,0,0,0,0]]
As = (16,32,64)
F = start
for a in range(1,65):
    F = step(F,2*(a-1),2)
    if a in As:
        G = F
        for b in range(1,17):
            G = step(G,2*a+8*(b-1),8)
            screen(G,"2->8",a,b)

F = start
for b in range(1,17):
    F = step(F,8*(b-1),8)
    G = F
    for a in range(1,65):
        G = step(G,8*b+2*(a-1),2)
        if a in As:
            screen(G,"8->2",a,b)

print("nonzero row counts by (order,a):",rowcounts)
print("minor counts [negative,zero,positive]:",counts)
for key,(num,den,where) in sorted(closest.items()):
    print(key,"minimum strictly positive full det/product(diagonal):",
          "floor(10^20 * ratio) =",10**20*num//den,"at (a,b,i)",where)
print("first negative (order,a,b,i,matrix,indices,scaled determinant,B,C):",firstbad)
```
