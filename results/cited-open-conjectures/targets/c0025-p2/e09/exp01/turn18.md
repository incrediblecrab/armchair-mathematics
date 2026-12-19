```python
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod
import numpy as np
from sympy import Matrix, Rational, divisors, factorint, mobius, totient
from sympy.matrices.normalforms import hermite_normal_form

def co3_packets():
    # Order, cyclic normalizer, element centralizer, trace on the 23-space,
    # fixed points on 276 and on the two involution classes, prime-power maps.
    # Row numbers are zero-based; the last entries map g to g^p for p|order.
    G = 495766656000
    raw = [
        (1,G,G,23,276,2608200,170775), (2,190080,190080,-1,12,1288,495,0),
        (2,2903040,2903040,7,36,7560,631,0), (3,9072,4536,-1,0,63,0,0),
        (3,58320,29160,5,15,270,135,0), (3,699840,349920,-4,6,0,351,0),
        (4,3072,1536,3,8,72,15,2), (4,46080,23040,-5,16,360,31,2),
        (5,1200,300,3,6,15,0,0), (5,6000,1500,-2,1,0,25,0),
        (6,144,72,-1,0,7,0,3,1), (6,216,108,-1,3,10,9,4,1),
        (6,432,216,1,3,18,7,4,2), (6,2592,1296,-2,0,0,19,5,2),
        (6,8640,4320,4,6,0,31,5,2), (7,252,42,2,3,0,3,0),
        (8,128,32,1,2,4,3,6), (8,768,192,-3,6,12,7,6),
        (8,768,192,1,2,12,7,6), (9,486,81,2,3,0,0,5),
        (9,972,162,-1,0,0,9,5), (10,80,20,-1,2,3,0,8,1),
        (10,240,60,2,1,0,1,9,2), (11,110,22,1,1,1,0,0),
        (12,144,36,1,1,0,1,12,7), (12,192,48,0,2,0,3,14,6),
        (12,576,144,-2,4,0,7,14,7), (14,84,14,0,1,0,1,15,2),
        (15,120,15,0,0,0,0,8,4), (15,240,30,1,1,0,1,9,5),
        (18,108,18,1,0,0,1,20,13), (20,80,20,0,1,0,1,22,7),
        (21,252,21,-1,0,0,0,15,3), (22,110,22,-1,1,1,0,23,1),
        (23,253,23,0,0,0,0,0), (24,192,24,-2,2,0,1,25,18),
        (24,192,24,0,0,0,1,25,17), (30,240,30,-1,1,0,1,29,22,14)]
    r=len(raw)
    orders=[v[0] for v in raw]
    phi=lambda k:int(totient(k))
    sizes=[G//v[1]*phi(v[0]) for v in raw]
    assert sum(sizes)==G
    ordinary=sum(s*v[2]//G for s,v in zip(sizes,raw))
    assert ordinary==42
    pmap=[dict(zip(sorted(factorint(v[0])),v[7:],strict=True)) for v in raw]
    def power(i,k):
        for p,a in factorint(gcd(orders[i],k)).items():
            for _ in range(a): i=pmap[i][p]
        return i
    pw=[[power(i,k) for i in range(r)] for k in range(32)]
    for i,d in enumerate(orders):
        for j in divisors(d):
            assert orders[power(i,j)]==d//j
            for k in divisors(d//j):
                assert power(power(i,j),k)==power(i,j*k)
    hrows=[tuple(v[j] for v in raw) for j in range(3,7)]
    one=(1,)*r
    def inner(x,y):
        a=sum(s*b*c for s,b,c in zip(sizes,x,y))
        assert a%G==0
        return a//G
    def mul(x,y):return tuple(a*b for a,b in zip(x,y))
    def exterior(x,n):
        out=[one]
        for j in range(1,n+1):
            v=tuple(sum((-1)**(k-1)*x[pw[k][i]]*out[j-k][i] for k in range(1,j+1))
                    for i in range(r))
            assert all(a%j==0 for a in v)
            out.append(tuple(a//j for a in v))
        return out[1:]
    def oriented(x):
        return x if next((a for a in x if a),1)>0 else tuple(-a for a in x)
    units=set()
    short=set()
    def register(x):
        x=oriented(x)
        n=inner(x,x)
        if n==1: units.add(x)
        if 0<n<=6: short.add(x)

    rows={one,*hrows,*exterior(hrows[0],11),*exterior(hrows[1],5)}
    for x in hrows[2:]:rows.update(exterior(x,2))
    # Rational induction from each cyclic subgroup. A packet of primitive
    # characters of order u may be divided after induction by the common
    # orbit length of the normalizer, or by any certified divisor thereof.
    for i,(d,N,C,*_) in enumerate(raw):
        for u in divisors(d):
            e=N//C
            scale=e//gcd(e,phi(d)//phi(u))
            val=[Fraction() for _ in raw]
            for k in range(d):
                j=power(i,k)
                a=u//gcd(u,k)
                ram=int(mobius(a))*phi(u)//phi(a)
                val[j]+=Fraction(G*ram,sizes[j]*d*scale)
            assert all(a.denominator==1 for a in val)
            rows.add(tuple(map(int,val)))
    rows.update(mul(x,y) for x,y in combinations([one]+exterior(hrows[0],8),2))
    for x in rows: register(x)
    # |C_G(g)| on the rational class of g and 0 elsewhere is a virtual
    # character: its scalar products with ordinary characters are Galois traces.
    basis=[tuple(v[2] if j==i else 0 for j in range(r)) for i,v in enumerate(raw)]
    weights=[isqrt(s<<16) for s in sizes]
    def reduce_lattice(new):
        nonlocal basis
        for off in range(0,len(new),64):
            D=prod(abs(row[i]) for i,row in enumerate(basis))
            H=hermite_normal_form(Matrix(new[off:off+64]+basis).T,D=D)
            basis=[tuple(map(int,row)) for row in H.T.tolist()]
        det=prod(abs(row[i]) for i,row in enumerate(basis))
        vol=Fraction(det*det*prod(sizes),G**r)
        assert vol.denominator==1
        W=[[a*b for a,b in zip(x,weights)] for x in basis]
        try:
            from flint import fmpz_mat
        except ImportError:
            reduced=Matrix(W).lll(delta=Rational(3,4)).tolist()
        else:
            reduced=fmpz_mat(W).lll().tolist()
        result=[]
        for row in reduced:
            assert all(int(x)%w==0 for x,w in zip(row,weights))
            result.append(tuple(int(x)//w for x,w in zip(row,weights)))
        return vol.numerator,result

    def residual(x):
        for y in units:
            c=inner(x,y)
            if c:x=tuple(a-c*b for a,b in zip(x,y))
        return x
    def certificate():
        U=sorted(units)
        pool=sorted((inner(x,x),x) for x in short if inner(x,x)>1 and
                    all(inner(x,y)==0 for y in U))
        def pick(i,R,slots,budget):
            if slots==0:return R if budget==0 else None
            if len(pool)-i<slots or budget<2*slots:return None
            for j in range(i,len(pool)):
                n,x=pool[j]
                if n>budget-2*(slots-1):break
                if any(inner(x,y) for y in R):continue
                ans=pick(j+1,R+[x],slots-1,budget-n)
                if ans is not None:return ans
        ans=pick(0,[],r-len(U),ordinary-len(U))
        return None if ans is None else sorted(U+ans)
    last=None
    for step in range(5):
        vol,B=reduce_lattice(sorted(rows))
        for x in B:register(x)
        for _ in range(3):
            Z=[residual(x) for x in B]
            for x in Z: register(x)
            for x,y in combinations(Z,2):
                if not any(x) or not any(y):continue
                m=inner(x,x)+inner(y,y)
                a=inner(x,y)
                if m-2*abs(a)<=6:
                    register(tuple(v+(-1 if a>0 else 1)*w for v,w in zip(x,y)))
        print("Co3 rational virtual character lattice",step,"squared volume",vol,
              "irreducibles certified by norm one",len(units),"short vectors",len(short),flush=True)
        ans=certificate()
        if ans is not None:
            print("Co3 ordinary degrees and Galois packet sizes",
                  [(x[0]//inner(x,x),inner(x,x)) for x in ans],flush=True)
            print("PACKETS: rows in turn-17 rational class order",flush=True)
            for row in ans: print(list(row))
            # 38 orthogonal rational virtual characters, with squared norms
            # summing to 42, must use disjoint ordinary constituents of
            # multiplicity +/-1. Thus each is exactly one Galois packet,
            # with sign fixed by its positive degree.
            return
        if vol==last:break
        last=vol
        small=sorted(set(B)|units,key=lambda x:(inner(x,x),abs(x[0])))
        rows={mul(x,y) for x in small[:45] for y in small[:12]}
        for x in small[:38]:rows.update(exterior(x,3))
    print("No complete Co3 packet certificate; not using an incomplete character table.")
co3_packets()
```
