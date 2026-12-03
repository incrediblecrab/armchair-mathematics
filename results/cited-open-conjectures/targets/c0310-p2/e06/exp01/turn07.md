```python
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb

H = [Q(0)]
for j in range(1, 259):
    H.append(H[-1] + Q(1, j))

# Use the conservative derivative bounds from turn 6, including r*h
# for collisions. Check the entire finite triangle, not just r<=128.
def fails(r, M):
    u, h, B = H[M]-1, H[r-1], comb(r, 2)
    ins2 = max(0, (M+1)*(H[M+1]-H[3])/2)
    ins3 = max(0, (M+2)*(H[M+2]-H[5])/3)
    a = ins3+B-1-4*u-6*h
    b = comb(B, 2)-3-B*(u+h)-u*h-r*h*(u+h)
    return a < 0 or a*ins2+b < 0

exception = {r: [M for M in range(r, 256) if fails(r, M)]
             for r in range(2, 256)}
exception = {r: ms for r, ms in exception.items() if ms}
print("All exceptional (order, max N) pairs, ranges inclusive:",
      [(r, min(ms), max(ms), len(ms)) for r, ms in exception.items()])
assert all(ms == list(range(min(ms),max(ms)+1)) for ms in exception.values())

# Independently of the shift expansion, compute directly in Z[t]/(t^4)
# from (8.1), with a cached Laplace expansion along the last row.
@cache
def f(n):
    v = [1,0,0,0]
    for h in range(1,n+1):
        a,b = n+1-h,h
        v = [a*v[0], a*v[1]+b*v[0], a*v[2]+b*v[1], a*v[3]+b*v[2]]
    return tuple(v)

@cache
def minor(J):
    if not J: return (1,0,0,0)
    i = len(J)-1
    z0=z1=z2=z3=0
    for j,n in enumerate(J):
        a,b,c,d = f(i+n)
        e,g,h,k = minor(J[:j]+J[j+1:])
        sg = -1 if (i-j)%2 else 1
        z0 += sg*a*e
        z1 += sg*(a*g+b*e)
        z2 += sg*(a*h+b*g+c*e)
        z3 += sg*(a*k+b*h+c*g+d*e)
    return z0,z1,z2,z3

counts=[0,0,0]
zero=[]
for r,ms in exception.items():
    bysign=[0,0,0]
    least=None
    for M in ms:
        for x in combinations(range(M-1),r-1):
            J=x+(M-1,)
            v=minor(J)
            c=v[3]
            bysign[(c>0)-(c<0)+1]+=1
            if c==0: zero.append((J,sum(J)+comb(r,2)))
            if c>0 and (least is None or c<least[0]):
                least=(c,J)
            if c<0:
                print("NEGATIVE VERIFIED, consecutive rows, J, degree, coefficients 0..3:",
                      tuple(range(r)),J,sum(J)+comb(r,2),v)
                raise SystemExit
    assert sum(bysign)==sum(comb(m-1,r-1) for m in ms)
    print("r, counts (-,0,+), smallest positive cubic and J:",r,bysign,least)
    counts=[a+b for a,b in zip(counts,bysign)]
print("all finite exceptions, counts (-,0,+):",sum(counts),counts)
print("zero cubics with total degrees:",zero)

# Exact cross-check of the collision bound used for W1''/2:
# at a collision p_i'(1) = 1 + sum_{j!=i} p_j(1)/(N_i-N_j).
# This improves r*h to h and does not rely on separated clusters.
checked=0
for r in range(2,8):
    for N in combinations(range(1,12),r):
        R=[]
        for i,n in enumerate(N):
            v=Q(1)
            for j,m in enumerate(N):
                if j!=i: v*=Q(n+1-m,n-m)
            R.append(v)
        loss=Q(0)
        for i,n in enumerate(N[:-1]):
            if N[i+1]!=n+1: continue
            dp=Q(-1)
            for j,m in enumerate(N):
                if j not in (i,i+1): dp*=Q(n+1-m,n-m)
            pf=1+sum(R[j]/(n-m) for j,m in enumerate(N) if i!=j)
            assert dp==pf<=0
            loss-=n*(H[n]-1)*dp
            checked+=1
        assert loss<=H[r-1]*sum(n*(H[n]-1)*p for n,p in zip(N,R))
print("individual collision partial-fraction identities checked:",checked)
```
