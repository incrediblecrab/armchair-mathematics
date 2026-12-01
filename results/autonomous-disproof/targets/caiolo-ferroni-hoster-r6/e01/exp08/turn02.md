```python
from functools import cache
from itertools import product
from math import comb, prod

T = sorted((t for t in product(range(6), repeat=3) if sum(t) <= 5), key=sum)
S = [s for s in range(16) if not s & (s << 1)]
C = [[sum((-1)**(5-h-m.bit_count()) for s in S
          if s.bit_count() == h and not s & m) for h in range(3)] for m in range(32)]

def model(q):
    den = [prod(q**n-q**j for j in range(n)) for n in range(6)]
    @cache
    def G(n,i):
        return 0 if i>n else prod(q**n-q**j for j in range(i))//den[i]
    flags = {}
    gam = [{}, {}, {}]
    # X=q^d, Y=q^a, Z=q^(b-a); q^b=YZ. Scale each gamma by den[5].
    factors = [[1]]
    for n in range(5):
        old = factors[-1]
        factors.append([a-q**n*b for a,b in zip([0]+old,old+[0])])
    for t in T:
        k,i,j = t
        r = sum(t)
        f = {0:1}
        for (l,u,v),fu in flags.items():
            if not l+u+v or l>k or u>i or v>j:
                continue
            n = G(k,l)*G(i,u)*G(j,v)*q**((k-l)*(u+v))
            bit = 1 << (l+u+v-1)
            for m,val in fu.items():
                f[m|bit] = f.get(m|bit,0)+n*val
        flags[t] = f
        bit = 1 << (r-1) if r else 0
        den_t = den[k]*den[i]*den[j]*q**(k*(i+j))
        scale, rem = divmod(den[5],den_t)
        assert not rem
        w = [scale*sum(v*C[m|bit][h] for m,v in f.items()) for h in range(3)]
        for p,cp in enumerate(factors[k]):
            for s,cs in enumerate(factors[i]):
                for z,cz in enumerate(factors[j]):
                    mon = (p+i+j,s+z,z)
                    n = cp*cs*cz
                    for h,P in enumerate(gam):
                        P[mon] = P.get(mon,0)+n*w[h]
    D = {}
    for h,l,mul in [(1,1,1),(0,2,-4)]:
        for (i,j,k),v in gam[h].items():
            for (p,s,t),w in gam[l].items():
                mon = (i+p,j+s,k+t)
                D[mon] = D.get(mon,0)+mul*v*w
    return den[5], gam, {m:v for m,v in D.items() if v}

def shift(P, axis, base, tail):
    R = {}
    for m,c in P.items():
        n = m[axis]
        for j in range(n+1 if tail else 1):
            t = m[:axis]+(j,)+m[axis+1:]
            R[t] = R.get(t,0)+comb(n,j)*base**(n-j)*c
    return {m:v for m,v in R.items() if v}

def boxes(q,D,thresholds):
    # A finite dimension cell is evaluated; a tail cell is translated by its
    # lower endpoint. Nonnegative monomial coefficients certify the whole box.
    good,fail,zero = 0,[],0
    def visit(axis,P,cell):
        nonlocal good,zero
        if axis==3:
            d,a,e = (v for v,_ in cell)
            if d+2*a+e<6:
                assert not any(tail for _,tail in cell)
                return
            assert P.get((0,0,0),0)>0, ("nonpositive at corner",cell)
            bad = [m for m in P if P[m]<0]
            if bad:
                fail.append((cell,len(bad),max(bad,key=sum)))
            else:
                good += 1
                zero += len(P)
            return
        for n in range((1,1,0)[axis],thresholds[axis]+1):
            tail = n==thresholds[axis]
            visit(axis+1,shift(P,axis,q**n,tail),cell+((n,tail),))
    visit(0,D,())
    return good,fail,zero

for q in (2,3,4,5,8,16,101,256):
    L,gam,D = model(q)
    def val(P,x,y,z):
        return sum(c*x**i*y**j*z**k for (i,j,k),c in P.items())
    g = tuple(val(P,q,q**3,1)//L for P in gam)
    assert val(D,q,q**3,1)==L**2*(g[1]**2-4*g[0]*g[2])
    if q==2:
        assert g==(7168,104752,121384)
    for th in ((4,3,3),(6,5,5)):
        good,fail,ncoeff = boxes(q,D,th)
        print("q",q,"tail thresholds d,a,b-a",th,"certified boxes",good,
              "failed",len(fail),"positive coefficients",ncoeff,
              "failure examples",fail[:4],flush=True)
        if not fail:
            break
```
