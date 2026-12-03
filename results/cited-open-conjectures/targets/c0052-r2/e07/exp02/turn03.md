```python
from math import comb, factorial as fac
from fractions import Fraction as Q
from functools import cache
from sympy import integer_nthroot

# Independent extraction in U=y+z, V=y-z. Under insertion these become
# U/(1-w), V/(1+w), and BC is the difference of their squares divided by 4.
@cache
def H(A,B,n):
    if n < 0:
        return 0
    if not B:
        return comb(n+A-1,A-1) if A else int(n == 0)
    if not A:
        return (-1)**n*comb(n+B-1,B-1)
    def pole(a,b):
        return sum(Q(comb(b+a-i-1,a-i)*comb(n+i-1,i-1),2**(b+a-i))
                   for i in range(1,a+1))
    return pole(A,B)+(-1)**n*pole(B,A)

@cache
def channel(a,j,k,q):
    # Source U^(2a-2j)V^(2j). Separate the x-exponent multiplier e.
    # Common outer scalar for b>0: binom(q-b+e-1,b-1)/(b*4^b).
    b = k-a
    plain, times_e = [0]*(k+1), [0]*(k+1)
    for l in range(b+1):
        m = j+l
        A,B = 2*(k-m),2*m
        z = (-1)**l*comb(b,l)
        if b:
            times_e[m] = z*H(A,B,q-b)
            plain[m] = z*(2*(a-j)*H(A+1,B,q-b-1)-2*j*H(A,B+1,q-b-1))
        else:
            plain[m] = H(A,B,q)
    return plain,times_e

# On each parity the pole formula is polynomial in q for q>=2k.
# Certify its leading coefficient and a two-power loss in every
# interior U,V coordinate, separately for both parts of the kernel.
verified = 0
for k in range(1,6):
    for a in range(1,k+1):
        for j in range(a+1):
            for parity in (0,1):
                for part in range(1+int(a<k)):
                    D = 2*k-int(a==k)-part
                    seq = [channel(a,j,k,2*k+parity+2*n)[part] for n in range(D+1)]
                    for m in range(k+1):
                        z = [v[m] for v in seq]
                        while len(z)>2:
                            z = [y-x for x,y in zip(z,z[1:])]
                        top = z[1]-z[0] if len(z)==2 else z[0]
                        endpoint = int(j==0 and m==0)+(-1)**parity*int(j==a and m==k)
                        expect = endpoint*(2*a if part==0 and a<k else 1)
                        assert top == 2**D*expect
                        if 0<m<k:
                            assert not any(z)
                        verified += 1
print("exact parity-polynomial leading-coordinate checks:", verified)

def exact(profile,s):
    K = 4+s
    rows,size = {0:[1]},0
    for q in profile:
        nxt = {}
        for k in range(min(K,(size+q+1)//2)+1):
            out = [0]*(k+1)
            for a,row in rows.items():
                if a>k:
                    continue
                b,e = k-a,size+1-2*a
                if b and q-b+e-1<b-1:
                    continue
                scalar = Q(comb(q-b+e-1,b-1),b*4**b) if b else 1
                for j,c in enumerate(row):
                    plain,times_e = channel(a,j,k,q)
                    for m in range(k+1):
                        out[m] += c*scalar*(plain[m]+e*times_e[m])
            if any(out):
                nxt[k] = out
        rows,size = nxt,size+q
    v = [0]*(2*K+1)
    for m,c in enumerate(rows.get(K,[])):
        for h in range(2*m+1):
            for l in range(2*(K-m)+1):
                v[h+l] += c*(-1)**h*comb(2*m,h)*comb(2*(K-m),l)
    assert all(Q(x).denominator==1 for x in v) and not any(v[1-s::2])
    r = list(map(int,v[s::2]))
    assert r == r[::-1] and len(r)==5
    return r[0],r[1]-4*r[0],r[2]-2*r[1]+2*r[0]

assert exact((2,2,4),0)==(1,179,288)
assert exact((2,2,5),1)==(1,82,100)

grid = 10**80
def root(x,d):
    v = int(integer_nthroot(x.numerator*grid**d//x.denominator,d)[0])
    return Q(v,grid),Q(v+1,grid)

def C(a,L):
    return sum(Q(2*h,fac(h)*fac(2*h-1)*fac(a-h)*fac(2*a))*L**(3*a-h-1)
               for h in range(1,a+1))

def neighbors(bounds,n,par):
    lo,hi = bounds
    def down(x):
        return 2*((x*n-par)//2)+par
    def up(x):
        return -2*((-x*n+par)//2)+par
    assert down(lo)==down(hi) and up(lo)==up(hi)
    return sorted({down(lo),up(hi)})

# Include BOTH neighboring integers of prescribed parity for BOTH blocks;
# this covers nearest, upward and downward rounding, including mixed rules.
for s,cuts in [(0,(16,17)),(1,(25,24))]:
    k = 4+s
    L = root(Q(1,fac(2*k-1)),k-1)
    M = (root(fac(k)*C(k,L[0])/L[0],k-1)[0],
         root(fac(k)*C(k,L[1])/L[1],k-1)[1])
    residual = {}
    p = 1
    while M[0]*p**9 < max(cuts)+2:
        for rp in (0,1):
            sigma = (p+rp)%2
            for r in neighbors(L,p**3,rp):
                for q in neighbors(M,p**9,(s-sigma)%2):
                    if min(r,q)<1 or (p+r+q)//2<4 or q>=cuts[sigma]:
                        continue
                    g = exact((p,r,q),s)
                    x,y,z = g
                    disc = y*y-4*x*z
                    assert min(g)>0 and disc>0
                    residual[p,r,q] = (disc,Q(4*x*z,y*y),g)
        p += 1
    least = min(residual,key=lambda v:residual[v][0])
    worst = max(residual,key=lambda v:residual[v][1])
    print("s, residual count, first p entirely covered by the kernel certificate:",s,len(residual),p)
    print("minimum discriminant, profile, gamma:",residual[least][0],least,residual[least][2])
    print("maximum quartic ratio, profile:",residual[worst][1],worst)
```
