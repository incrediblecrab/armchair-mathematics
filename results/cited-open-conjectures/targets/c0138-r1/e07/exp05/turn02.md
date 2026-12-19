```python
from functools import cache
from fractions import Fraction
from math import isqrt

S = 1 << 192
L = 70
assert 9*S < 4*3**(2*L+1)
def atanh2(u, v):
    assert 0 <= 3*u <= v
    if not u:
        return 0, 0
    a, b, low = 2*S*u, v, 0
    for i in range(L):
        low += a // ((2*i+1)*b)
        a *= u*u
        b *= v*v
    # Less than L scaled units lost to flooring; tail < one scaled unit.
    return low, low+L+1

ln2 = atanh2(1, 3)
@cache
def smalllog(x):
    e = x.bit_length()-1
    w = 1 << e
    l, u = atanh2(x-w, x+w)
    return e*ln2[0]+l, e*ln2[1]+u

def logbounds(x):
    shift = max(0, x.bit_length()-42)
    if not shift:
        return smalllog(x)
    w = x >> shift
    return shift*ln2[0]+smalllog(w)[0], shift*ln2[1]+smalllog(w+1)[1]

def ratio(A, B):
    return S*A[0]//B[1], -((-S*A[1])//B[0])

def convergents(lo, hi):
    u,v,w,x = lo,S,hi,S
    a0,b0,a1,b1 = 0,1,1,0
    while True:
        t, r = divmod(u,v)
        z, e = divmod(w,x)
        assert t == z
        a,b = t*a1+a0,t*b1+b0
        yield a,b
        u,v,w,x = v,r,x,e
        a0,b0,a1,b1 = a1,b1,a,b

@cache
def degrees(m):
    D = set()
    for i in range(1, isqrt(m)+1):
        if m%i == 0:
            D.update((i,m//i))
    return sorted(s for s in D if s >= 4)

def convergent(p,q,k,s):
    if q == 1:
        return (2*p-1)**s < (k << s) and k < (p+1)**s
    v = pow(p,-1,q)
    u = (p*v-1)//q
    return (p+u)**s < k*(q+v)**s and k*(2*q-v)**s < (2*p-u)**s

def gt(x,u,y,v):
    a,b = x.bit_length(),y.bit_length()
    if u*a <= v*(b-1): return False
    if u*(a-1) >= v*b: return True
    return x**u > y**v

pr = [i for i in range(2,128) if all(i%d for d in range(2,isqrt(i)+1))]
base = [i for i in pr if i<=31]
Ns = [1<<i for i in range(6,20)]
stat = {N:[0]*9 for N in Ns}
surv = []
for h in base:
    th = {C:ratio(smalllog(C),smalllog(h)) for C in pr if C!=h}
    for j in base:
        if j==h: continue
        rl,rh = th[j]
        cf = convergents(rl,rh)
        a,b = next(cf)
        for N in Ns:
            while b<=2*N:
                a,b = next(cf)
            assert max(abs(rl*b-a*S),abs(rh*b-a*S))*b < S
            inv = pow(a,-1,b)
            rn,rd = b*b+2*N**3,b*N*N
            den = S*rd
            v = stat[N]
            for C,(tl,tu) in th.items():
                if C==j: continue
                v[0] += 1
                found = False
                tlo = -((rn*S-b*tl*rd)//den)
                thi = (b*tu*rd+rn*S)//den
                for t in range(tlo,thi+1):
                    v[1] += 1
                    n = N+((-t*inv-N)%b)
                    if n>=2*N: continue
                    v[2] += 1
                    m,raw = divmod(a*n+t,b)
                    assert not raw
                    A,B = (m*S-n*rh-tu)*N*N,(m*S-n*rl-tl)*N*N
                    if A>=S or B<=-S: continue
                    assert -S<A<=B<S
                    found = True
                    v[4] += 1
                    surv.append((N,h,j,C,m,n))
                v[3] += not found

print("large sieve residual pairs:",len(surv),"largest n:",max(x[-1] for x in surv),flush=True)
rows = []
hi = [0,0]
for N,h,j,C,m,n in surv:
    H,T = h**m,C*j**n
    M,U = sorted((H,T))
    d = H-T
    assert d
    for s in degrees(m):
        e,r = divmod(n,s)
        p,q,k = h**(m//s),j**e,C*j**r
        P = abs(d)*p*q*k
        good = convergent(p,q,k,s)
        v = stat[N]
        v[5] += 1
        v[6] += good
        lp = logbounds(P)
        obj = (h,j,C,m,n,s)
        for z,X in enumerate((M,U)):
            v[7+z] += gt(X,2,P,3)
            hi[z] += gt(X,5,P,7)
            rows.append((z,good,*ratio(logbounds(X),lp),obj))

print("N : prime-choice blocks, t, congruence hits, blocks empty after residual, residual pairs, presentations, convergents, wins(min,max)")
for N in Ns:
    print(N,*stat[N])
print("totals",*[sum(stat[N][i] for N in Ns) for i in range(9)])
print("large-block gains >7/5 (min,max):",hi)
for z in (0,1):
    for eligible in (False,True):
        group = sorted((r for r in rows if r[0]==z and (not eligible or r[1])),key=lambda r:-r[2])
        _,good,lo,up,obj = group[0]
        runner = max(r[3] for r in group[1:])
        assert runner < lo
        h,j,C,m,n,s = obj
        p,q,k = h**(m//s),j**(n//s),C*j**(n%s)
        H,T = h**m,C*j**n
        X = (min,max)[z](H,T)
        P = abs(H-T)*p*q*k
        print("large-block gain winner: numerator",("min","max")[z],"convergents only",eligible,
              "tuple",obj,"is convergent",good,
              "floor(10^9 gain)",lo*10**9//S,"runner upper ceiling",-((-runner*10**9)//S))
        if max(X,P).bit_length()<700:
            print("  exact log(X)/log(P):",X,P,"R:",Fraction(X**2,P**3))
```
