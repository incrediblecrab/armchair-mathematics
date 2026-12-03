```python
from math import gcd, isqrt
from collections import Counter
import numpy as np

# Use the rank <= 1 bound for this specific sextet from the research log.
# Independently compute the infinity-disk test at each new prime.
F = (0, 6, 15, 21, 22, 23)
edges = (-20, -28, -70, 420, 210)
Y = 58800
assert np.prod([-e for e in edges], dtype=object) == Y**2

class ChartFailure(Exception):
    pass

def jac(p):
    M = p*p
    def poly(a):
        a = [v % M for v in a]
        while a and not a[-1]:
            a.pop()
        return tuple(a)
    def add(a,b):
        c = list(a) + [0]*max(0,len(b)-len(a))
        for i,v in enumerate(b):
            c[i] += v
        return poly(c)
    def scale(a,s):
        return poly(s*v for v in a)
    def sub(a,b):
        return add(a,scale(b,-1))
    def mul(a,b):
        if not a or not b:
            return ()
        c = [0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j] += x*y
        return poly(c)
    def unit(c):
        if c % p == 0:
            raise ChartFailure
        return pow(c,-1,M)
    def div(a,b):
        if not b:
            raise ChartFailure
        c = list(a)
        q = [0]*max(0,len(a)-len(b)+1)
        inv = unit(b[-1])
        for k in reversed(range(len(q))):
            q[k] = t = c[k+len(b)-1]*inv % M
            for j,y in enumerate(b):
                c[k+j] -= t*y
        return poly(q),poly(c[:len(b)-1])
    def exact(a,b):
        q,r = div(a,b)
        assert not r
        return q
    def rem(a,b):
        return div(a,b)[1]
    def inverse(a,b):
        r,s = b,rem(a,b)
        t,v = (), (1,)
        while s:
            q,w = div(r,s)
            r,s,t,v = s,w,v,sub(t,mul(q,v))
        if len(r) != 1:
            raise ChartFailure
        return rem(scale(t,unit(r[0])),b)
    f = (1,)
    for e in edges:
        f = mul(f,poly((-e,1)))
    D = ((0,1),poly((Y,)))
    def reduce(U,V):
        if len(U) > 3:
            W = exact(sub(f,mul(V,V)),U)
            if not W:
                raise ChartFailure
            U = scale(W,unit(W[-1]))
            V = rem(scale(V,-1),U)
        assert len(U) <= 3 and not rem(sub(f,mul(V,V)),U)
        return U,V
    def twice(P):
        u,v = P
        k = rem(mul(exact(sub(f,mul(v,v)),u),inverse(scale(v,2),u)),u)
        return reduce(mul(u,u),add(v,mul(u,k)))
    def plus_D(P):
        u,v = P
        w,z = D
        k = rem(mul(sub(z,v),inverse(u,w)),w)
        return reduce(mul(u,w),add(v,mul(u,k)))
    def multiple(n):
        P = D
        for bit in bin(n)[3:]:
            P = twice(P)
            if bit == '1':
                P = plus_D(P)
        return P
    def log_direction(n):
        # Compare T=jD and T+nD in a common nonspecial degree-two chart.
        # If u changes to u+p*b, the two log coordinates divided by p
        # are -[X](X^k*b/(2v) mod u), for k=0,1.
        for j in range(2,162):
            try:
                u,v = multiple(j)
                w,z = multiple(j+n)
                if len(u) != 3 or len(w) != 3:
                    continue
                if (u[1]*u[1]-4*u[0]) % p == 0:
                    continue
                assert all((u[i]-w[i])%p == 0 for i in range(3))
                assert all(t%p == 0 for t in sub(v,z))
                b = poly((w[i]-u[i])//p for i in range(2))
                h = rem(mul(b,inverse(scale(v,2),u)),u)
                h1 = rem(mul((0,1),h),u)
                return j,tuple(-((l+(0,0))[1]) % p for l in (h,h1))
            except ChartFailure:
                continue
        return None
    return log_direction

def jac_order(p):
    # #Sym^2(C)(Fp) = (#C(Fp)^2 + #C(Fp^2))/2 = #J(Fp)+p.
    chi = np.full(p,-1,dtype=np.int64)
    r = np.arange(1,p,dtype=np.int64)
    chi[r*r % p] = 1
    chi[0] = 0
    d = int(np.flatnonzero(chi == -1)[0])
    x = np.arange(p,dtype=np.int64)
    f = np.ones(p,dtype=np.int64)
    norm = np.ones((p,p),dtype=np.int64)
    for e in edges:
        f = f*((x-e)%p)%p
        norm = norm*(((x[:,None]-e)**2-d*x[None,:]**2)%p)%p
    c1 = p+1+int(chi[f].sum())
    c2 = p*p+1+int(chi[norm].sum())
    assert (c1*c1+c2)%2 == 0
    return (c1*c1+c2)//2-p

lo,hi = F[-1]-69,69
windows = [((1<<70)-1)<<(s-lo) for s in range(lo,1)]
certs,failed = [],[]
for p in range(5,252,2):
    if any(p%d == 0 for d in range(2,isqrt(p)+1)):
        continue
    if Y%p == 0 or len({e%p for e in edges}) < 5 or len({i%p for i in F}) < 6:
        continue
    n = jac_order(p)
    ans = jac(p)(n)
    if ans is None:
        failed.append((p,"no chart"))
        continue
    j,(l0,l1) = ans
    if p == 59:
        print("replayed 59 witness (#J,chart j,log/p):",n,j,(l0,l1))
        assert n == 3296
    if not l1:
        failed.append((p,("zero transverse coordinate",l0,l1)))
        continue
    # The global logarithm line is spanned by (l0,l1) mod p.
    # Its annihilator is nonzero at X=0 because l1 != 0 and 2Y is a unit.
    qr = {a*a%p for a in range(1,p)}
    ch = [0 if not a else 1 if a in qr else -1 for a in range(p)]
    choices = []
    for sign in (-1,1):
        for t in range(p):
            if all(ch[(t+i)%p] != -sign for i in F):
                m = sum(1<<(i-lo) for i in range(lo,hi+1) if ch[(t+i)%p] != -sign)
                choices.append((sign,t,m))
    certs.append((p,n,j,l0,l1,choices))
print("disk-certified primes:",[v[0] for v in certs])
print("uncertified good primes:",failed)
print("histogram of numbers of compatible signed translates:",
      sorted(Counter(len(v[-1]) for v in certs).items()))

def survivors(m):
    return any((m&w).bit_count() >= 14 for w in windows)

# Test the sextet itself, so any exclusion applies also to every containing
# seven-pattern, in either orientation, regardless of its seventh index.
pool = {(1<<(hi-lo+1))-1}
used = []
for p,n,j,l0,l1,opts in sorted(certs,key=lambda c:(len(c[-1]),c[0])):
    old = pool
    pool = {m&b for m in old for _,_,b in opts if survivors(m&b)}
    used.append(p)
    print("intersection witness (p,#J,j,log0,log1), translates, live before/after:",
          (p,n,j,l0,l1),[(z,t) for z,t,_ in opts],len(old),len(pool))
    if not pool:
        break
print("sextet alone rules out every 70-window:",not pool,"primes used:",used)

# If a prime forbids the sextet outright, also look for the smallest
# certificate that genuinely needs an intersection of several primes.
nonempty = sorted((c for c in certs if c[-1]),key=lambda c:(len(c[-1]),c[0]))
pool = {(1<<(hi-lo+1))-1}
for p,n,j,l0,l1,opts in nonempty:
    new = {m&b for m in pool for _,_,b in opts if survivors(m&b)}
    print("nonempty-choice intersection:",(p,n,j,l0,l1),
          [(z,t) for z,t,_ in opts],"live",len(pool),"->",len(new))
    pool = new
    if not pool:
        break
```
