```python
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd, isqrt, prod
from sympy import factorint

# Search for rational lifts. A single legal rational b-orbit can certify
# infinitely many finite fields by reduction, without a field-by-field search.
def rationals(H):
    return sorted({F(a,b) for a in range(-H,H+1) if a for b in range(1,H+1)},
                  key=lambda x:(max(abs(x.numerator),x.denominator),abs(x),x))

def matching_sets(m):
    return [[u for u in combinations(range(m),j)
             if all((i+1)%m not in u for i in u)] for j in range(1,m//2+1)]

def rational_seeds(m, ts):
    out = set()
    for t in ts:
        if m==4:
            if t in (-1,1): continue
            d=(1+t)/(t-1)
            z=(1,t,-t*d,d)
        elif m==5:
            if t==-1: continue
            x=t/(1+t)
            z=(1,t,-t,x,-1-x)
        else:
            B,D=t+1,1+2/t
            x=2*B**2/(2-t*t)
            z=(1,B,-B*D,D,1,x,-1-x)
        if all(z): out.add(tuple(map(F,z)))
    if m in (5,7):
        # The last two edges are adjacent, so every matching sum is affine
        # in those two weights. Solve M1=M2=0, then test M3 if present.
        vals=tuple(i for i in range(-9,10) if i)
        for tail in product(vals, repeat=m-3):
            u=(1,)+tail
            if u[-1]==1: continue
            g=sum(u)
            K=sum(u[i]*u[j] for i in range(len(u)) for j in range(i+2,len(u)))
            e=F((g-1)*g-K,1-u[-1])
            f=-g-e
            if not e or not f: continue
            z=u+(e,f)
            if m==7 and sum(z[i]*z[(i+2)%7]*z[(i+4)%7] for i in range(7)): continue
            out.add(tuple(map(F,z)))
    sets=matching_sets(m)
    for z in out:
        assert all(sum(prod(z[i] for i in u) for u in group)==0 for group in sets)
    return sorted(out)

def legal(z,s):
    a,b,c,d=1,0,0,1
    for v in z: a,b,c,d=-a-s*v*c,-b-s*v*d,a,b
    if c:
        D=(a-d)**2+4*b*c
        if D<0: return
        r=isqrt(D.numerator*D.denominator)
        if r*r!=D.numerator*D.denominator: return
        root=F(r,D.denominator)
        roots={(a-d+root)/(2*c),(a-d-root)/(2*c)}
    elif d!=a:
        roots=[b/(d-a)]
    elif b==0:
        roots=list(map(F,range(1,len(z)+3)))
    else:
        roots=[]
    for u in roots:
        bs=[]
        for v in z:
            if u in (-1,0): break
            bs.append(u)
            u=-1-s*v/u
        if len(bs)==len(z):
            assert u==bs[0]
            yield tuple(bs)

def rational_replay(bs):
    z=[x for b in bs for x in (-1-b,b,F(1))]
    n=len(z)
    w=[F(1)]
    for x in z[:-1]: w.append(1/(x*w[-1]))
    h=w[-1]*z[-1]
    if n%2: tail=[x*h if i%2 else x/h for i,x in enumerate(w)]
    else:
        assert h==-1
        tail=[-x for x in w]
    stats=[]
    for k in (2*n-5,2*n-4):
        L,R=[F(0)]*(k+1),[F(0)]*(k+1)
        vs=[]
        for j,x in enumerate(w+tail):
            side=j%2
            v,other=(R,L) if side else (L,R)
            vs.append((side,tuple(v)))
            v[0]+=x
            for i in range(2,k+1):
                v[i]=(R[0]*L[i-2] if i%4>=2 else L[0]*R[i-2])-other[i]
                if not side and i==2: L[1]=L[2]
        assert not any(L+R) and len(set(vs))==2*n
        for j,(side,v) in enumerate(vs):
            u=vs[(j+1)%(2*n)][1]
            l,r=(u,v) if side else (v,u)
            assert all(l[i]+r[i]==(r[0]*l[i-2] if i%4>=2 else l[0]*r[i-2])
                       for i in range(2,k+1))
        stats.append((k,len(set(vs))))
    return stats

ts=rationals(30)
scales=[(x,x.numerator,x.denominator) for x in rationals(40)]
for m in (4,5,7):
    seeds=rational_seeds(m,ts)
    powers=[(s,a**m,b**m) for s,a,b in scales]
    found=[]
    for z in seeds:
        K=prod(z)
        p,k=K.numerator,K.denominator
        for s,u,v in powers:
            den=k*v
            E=(den-4*p*u)*den
            if E<0: continue
            r=isqrt(E)
            if r*r!=E: continue
            for bs in legal(z,s):
                height=max(max(abs(b.numerator),b.denominator) for b in bs)
                found.append((height,bs,z,s))
    found.sort()
    print("m",m,"rational seeds",len(seeds),"legal (seed,scale,start) found",len(found),flush=True)
    common=0
    for height,bs,z,s in found:
        # Reduction is legal exactly when all b_i and 1+b_i are units.
        bad=prod(abs(b.numerator*(b+1).numerator*b.denominator) for b in bs)
        new=gcd(common,bad)
        if common and set(factorint(common))==set(factorint(new)): continue
        common=new
        print("  b =",','.join(map(str,bs)),"s =",s,"z =",','.join(map(str,z)),
              "bad primes of this orbit",sorted(factorint(bad)),
              "remaining bad primes",sorted(factorint(common)),
              "equation (1) replay",rational_replay(bs),flush=True)
```
