```python
from fractions import Fraction
from functools import lru_cache
from math import gcd, prod
from collections import Counter
from sympy import factorint

# Scan all in-range symplectic and orthogonal totally isotropic/singular
# k-space actions in ranks C>=2, B>=3 (odd q), D>=4. Counts use Jordan
# decomposition: every unipotent in a connected classical centralizer
# fixes a chamber, so each packet below has the same attainable dimensions.
cap = 4095

@lru_cache(None)
def sp(r,q):
    return q**(r*r)*prod(q**(2*i)-1 for i in range(1,r+1))

@lru_cache(None)
def orth(d,eps,q):
    if not d:
        assert eps==1
        return 1
    r = d//2
    if d%2:
        assert q%2
        return 2*sp(r,q)
    return 2*q**(r*(r-1))*(q**r-eps)*prod(q**(2*i)-1 for i in range(1,r))

def degrees(kind,m,eps,q):
    flags = den = 1
    result = {}
    for k in range(1,m+1):
        r = m-k+1
        if kind=="D":
            flags *= (q**(r-1)+eps)*(q**r-eps)//(q-1)
        else:
            flags *= (q**(2*r)-1)//(q-1)
        den *= (q**k-1)//(q-1)
        n,rem = divmod(flags,den)
        assert not rem
        if kind=="D" and eps==1 and k==m:
            assert n%2==0
            n //= 2
        if 1<n<=cap:
            result[k] = n
    return result

@lru_cache(None)
def labels(m,q):
    # For each reciprocal pair of degree-e irreducibles, or self-reciprocal
    # irreducible of degree 2e, retain one label. Omit the roots +1,-1.
    ans = []
    for e in range(1,m+1):
        for unitary in (False,True):
            mod = q**e+(1 if unitary else -1)
            seen = set()
            for j in range(mod):
                if j in seen:
                    continue
                orb = set()
                x = j
                while x not in orb:
                    orb.add(x)
                    x=x*q%mod
                dual = {(-v)%mod for v in orb}
                seen.update(orb|dual)
                if (2*j)%mod==0:
                    continue
                if unitary:
                    if len(orb)!=2*e:
                        continue
                    assert dual==orb
                elif len(orb)!=e or dual==orb:
                    continue
                ans.append((e,unitary,j%2))
    return tuple(ans)

def scan(kind,m,eps,q,deg):
    A = sp(m,q) if kind=="C" else orth(2*m+(kind=="B"),eps,q)
    if kind=="C":
        lift = A
        z = gcd(2,q-1)
    else:
        lift = A//(4 if q%2 else 2)  # Omega inside the full orthogonal group
        z = 2 if kind=="D" and q%2 and eps*(-1)**(m*((q-1)//2))==1 else 1
    N = lift//z
    totals = Counter()
    total = packets = 0

    def steps(bits,k,count):
        for _ in range(count):
            bits |= bits<<k
        return bits

    def receive(bits,both,mass):
        nonlocal total,packets
        total += mass
        packets += 1
        for k in deg:
            if not (bits>>k)&1:
                totals[k] += mass
            elif kind=="D" and eps==1 and k==m and not both:
                # The full orthogonal group interchanges the two families.
                # If only one occurs, exactly half this packet misses either.
                assert mass%2==0
                totals[k] += mass//2

    def residual(r,cen,u,bits,osign,spin,both):
        # The remaining eigenvalues are +1 and (in odd characteristic) -1.
        for b in (range(r+1) if q%2 else (0,)):
            a = r-b
            if kind=="C":
                cc = cen*sp(a,q)*sp(b,q)
                assert A%cc==0
                receive(steps(bits,1,r),True,(A//cc)*u*q**(2*a*a+2*b*b))
                continue
            da,db = 2*a+(kind=="B"),2*b
            for sa in ((1,) if da%2 or da==0 else (1,-1)):
                for sb in ((1,-1) if db else (1,)):
                    if kind=="D" and osign*sa*sb!=eps:
                        continue
                    if q%2 and spin*sb*(-1)**(b*((q-1)//2))!=1:
                        continue
                    cc = cen*orth(da,sa,q)*orth(db,sb,q)
                    assert A%cc==0
                    # In even characteristic the unipotent on the 1-primary
                    # component must lie in connected SO to belong to Omega.
                    ua = q**(2*a*(a if da%2 else a-1))
                    ub = q**(2*b*(b-1))
                    maxiso = a+b-(sa<0)-(sb<0)
                    receive(steps(bits,1,maxiso),both or (a>0 and sa==1)
                            or (b>0 and sb==1), (A//cc)*u*ua*ub)

    pp = labels(m,q)
    @lru_cache(None)
    def primary(e,unitary,h):
        Q = q**e
        sign = -1 if unitary else 1
        cc = Q**(h*(h-1)//2)*prod(Q**j-sign**j for j in range(1,h+1))
        return cc,Q**(h*(h-1))

    def rec(i,left,cen,u,bits,osign,spin,both):
        residual(left,cen,u,bits,osign,spin,both)
        for j in range(i,len(pp)):
            e,unitary,odd = pp[j]
            if e>left:
                break
            for h in range(1,left//e+1):
                cc,uu = primary(e,unitary,h)
                # Hyperbolic dual pairs allow e-steps, self-dual primaries
                # allow 2e-steps up to the Witt index of U_h(q^e).
                newbits = steps(bits,2*e,h//2) if unitary else steps(bits,e,h)
                # On a primary without -1, spinor norm is det((1+s)/2)
                # modulo squares; its character is (-1)^(orbit_exponent*h).
                rec(j+1,left-e*h,cen*cc,u*uu,newbits,
                    osign*(-1)**(h*unitary),spin*(-1)**(odd*h),
                    both or (not unitary and e%2==1))
    rec(0,m,1,1,1,1,1,False)
    assert total==lift,(kind,m,eps,q,total,lift)
    rows = []
    for k,n in deg.items():
        D,r = divmod(totals[k],z)
        assert not r
        rows.append((Fraction(D,N),kind,m,eps,q,k,n,N,D,325*D-89*N))
    return rows,packets

rows = []
for kind,lower in [("C",2),("B",3),("D",4)]:
    for m in range(lower,8):
        for eps in ((1,-1) if kind=="D" else (1,)):
            for q in range(2,32):
                if len(factorint(q))!=1 or (kind=="B" and q%2==0) or (kind,m,q)==("C",2,2):
                    continue
                deg = degrees(kind,m,eps,q)
                if deg:
                    rr,packets = scan(kind,m,eps,q,deg)
                    rows.extend(rr)
                    print(kind,m,("+" if eps==1 else "-"),q,"packets",packets,
                          "(k,degree,D,delta)",[(r[5],r[6],r[8],str(r[0])) for r in rr],
                          flush=True)
for kind in ("C","B","D"):
    batch = [r for r in rows if r[1]==kind]
    print("minimum",kind,min(batch),"actions",len(batch))
print("total tested",len(rows),"negative margins",sum(r[-1]<0 for r in rows))
```
