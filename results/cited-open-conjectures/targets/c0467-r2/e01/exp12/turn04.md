```python
from math import comb, gcd
from functools import cache
from collections import Counter
from sympy import divisors, primerange, mobius

def test_lift(p, m):
    q, n = p*p, p*p-1
    ds = divisors(n)[1:][::-1]
    E = comb(2*n,n)*m**n - 2**n
    B = p*comb(2*p-2,p-1)*m**(p-1) - 2**(p-1)
    rem = {}
    for d in ds:
        b = n//d
        rem[d,0] = comb(2*b,b)*m**b - 2**b
        rem[d,1] = (4*m)**b - 2**b if d%2==0 else 0
    orbit = Counter()
    for h in ds:
        for a in range(1+int(h%2==0)):
            w = 2*n//h
            c,r = divmod(rem[h,a], w)
            assert not r and c>=0
            orbit[0,h,a] = c
            for d in ds:
                if h%d==0:
                    rem[d,a*((h//d)%2)] -= c*w
    assert not any(rem.values())
    cap = (p-1)*2**(p-2)
    assert orbit[0,p-1,0] >= cap >= n-1
    s = ((B-2*p*(n-1))//2)%n
    orbit[0,p-1,0] -= n-1
    orbit[1,p-1,0] += n-1-s
    orbit[2,p-1,0] += s
    def mark(r,h,a,d,z):
        e = d or 1
        if h%e or z!=a*((h//e)%2):
            return 0
        w = 2*n//h
        if d==1: return w*p**(2-r)
        if d!=0: return w
        u,v = divmod(w*p**(2-r)*(p**r-1), n)
        assert not v
        return u
    def total(d,z):
        return sum(c*mark(r,h,a,d,z) for (r,h,a),c in orbit.items() if c)
    c,r = divmod(B-total(0,0),2*n)
    assert not r and c>=0
    orbit[2,1,0] += c
    reg,r = divmod(E-total(1,0),2*n*q)
    assert not r and reg>=0
    orbit[0,1,0] += reg
    for d in [1,0]+ds:
        f,e,b = (0,p,p) if d==0 else ((0,1,q) if d==1 else (1,d,n//d))
        j = f+b-1
        assert total(d,0)+2**j == e**(1-f)*comb(2*j,j)*m**j
        assert total(d,1)+2**j == (2**j if e%2 else (4*m)**b)
    return s,reg

for p in primerange(5,102):
    for m in (1,2,3,7,24,101):
        s, reg = test_lift(p,m)
        if p==5 and m<=3:
            print("uniform certificate p,m,full upgrades,regular orbits",p,m,s,reg)
print("exact full-character lift checks passed for all primes 5..101 and m=1,2,3,7,24,101")

# Independently count the fixed lattice vectors by positive/negative support
# and common mass, without using the volume or root-polytope h* formula.
@cache
def root(j,u):
    if not u or not j: return 1
    N=j+1
    return root(j,u-1)+sum(
        comb(N,a)*comb(N-a,b)*comb(u-1,a-1)*comb(u-1,b-1)
        for a in range(1,min(N-1,u)+1)
        for b in range(1,min(N-a,u)+1))
def cross(b,u):
    return sum(2**i*comb(b,i)*comb(u,i) for i in range(min(b,u)+1))
def times_factor(a,d,c):
    out=a+[0]*d
    for i,x in enumerate(a): out[i+d]+=c*x
    return out
def charpoly(p,m,d,z):
    q,n=p*p,p*p-1
    f,e,b = (0,p,p) if d==0 else ((0,1,q) if d==1 else (1,d,n//d))
    j=f+b-1
    det=[1]
    for i in range(f): det=times_factor(det,1,1 if z else -1)
    for i in range(b): det=times_factor(det,e,1 if z and e%2 else -1)
    if z:
        # Replace the signed coordinate-line factor 1+t by the height factor 1-t.
        quo=[]
        for c in det[:-1]: quo.append(c-(quo[-1] if quo else 0))
        assert times_factor(quo,1,1)==det
        det=times_factor(quo,1,-1)
    # After convolution the tail is a quasipolynomial of degree <=j (or b
    # for signed even cycles) on each residue mod e: enough exact zeros certify it.
    deg = (0 if e%2 else b) if z else j
    F=[]
    vals=[]
    for k in range(q+e*(deg+1)):
        F.append((1 if e%2 else cross(b,2*m*k//e)) if z else root(j,m*k//e))
        vals.append(sum(c*F[k-i] for i,c in enumerate(det[:k+1])))
    assert not any(vals[q:])
    expected = (2**j if e%2 else (4*m)**b) if z else e**(1-f)*comb(2*j,j)*m**j
    assert sum(vals)==expected
    return vals[:q]
def inner_test(p,m):
    q,n=p*p,p*p-1
    ds=divisors(n)[1:]
    C={(d,z):charpoly(p,m,d,z) for d in [1,0]+ds for z in [0,1]}
    cs={(d,l):sum(e*int(mobius(d//e)) for e in divisors(gcd(d,l)))
        for d in ds for l in range(n)}
    mins=[]
    for k in range(q):
        mult=[]
        for sign in (1,-1):
            v={d:C[d,0][k]+sign*C[d,1][k] for d in [1,0]+ds}
            nums=[v[1]+n*v[0]+q*sum(cs[d,l]*v[d] for d in ds) for l in range(n)]
            nums.append(n*(v[1]-v[0]))
            assert all(x%(2*q*n)==0 for x in nums)
            mult.extend(x//(2*q*n) for x in nums)
        mins.append(min(mult))
    print("inner products p,m",p,m,"minimum over all irreps in each degree",mins)
for p,m in [(3,1),(3,2),(5,1)]:
    inner_test(p,m)
```
