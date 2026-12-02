```python
from pathlib import Path
from itertools import combinations_with_replacement
from math import prod
import json
import sympy as sp

def ceildiv(a, b):
    return -((-a) // b)

def recover(d):
    # Independent fallback if the previous run's temporary file is unavailable.
    q = 1 << 72
    for k in range(2, 33):
        def extend(c, layers):
            if len(c) == (d + 1)//2:
                yield c, layers
                return
            edges = layers[-1]*(k-c[-1])
            for v in range(c[-1], k//2+1):
                if edges % v == 0:
                    yield from extend(c+(v,), layers+(edges//v,))
        for c, layers in extend((0,1), (1,k)):
            b = [k-v for v in c]
            w = [q*q*c[i]*b[i-1] for i in range(1,len(c))]
            def leading(t):
                p = [1,t]
                for a in w[:-1]:
                    p.append(t*p[-1]-a*p[-2])
                return p
            lo,hi = 0,k*q
            while hi-lo > 1:
                t = (hi+lo)//2
                p = leading(t)
                z = (t+q*b[-1])*p[-1]-w[-1]*p[-2]
                if min(p) <= 0 or z < 0:
                    lo = t
                elif z > 0:
                    hi = t
                else:
                    lo = hi = t
                    break
            L,H = leading(lo),leading(hi)
            assert min(L) > 0
            den = [q**r*prod(b[:r]) for r in range(len(c))]
            e = den[-1]
            def norm(p):
                return 2*sum(v*(a*(e//z))**2 for v,a,z in zip(layers,p,den))
            num = 2*sum(layers)*e*e
            if ceildiv(num,norm(H)) > num//norm(L):
                continue
            for r in range(2,len(c)):
                i,z = d-r,den[r]
                if (2*i*i*z >= d*d*(z+L[r]) and
                    i*i*(k*q+hi)*z >= (d-1)**2*k*q*(z+L[r])):
                    yield d,k,c
                    break

path = Path('/tmp/reflected-array-survivors-6ivta787.jsonl')
if path.is_file():
    survivors = [tuple(row[:3]) for row in map(json.loads,path.read_text().splitlines())]
else:
    survivors = [a for d in (11,15) for a in recover(d)]
print("Survivors of first multiplicity bound:",survivors,flush=True)

t = sp.symbols("t")
P = lambda x: sp.Poly(x,t,domain=sp.QQ)
S = 10**30

def mul(A,B):
    a,b=A
    c,d=B
    v=(a*c,a*d,b*c,b*d)
    return min(v),max(v)

def analyze(d,k,half):
    c = [half[i] if i<len(half) else k//2 if 2*i==d else k-half[d-i]
         for i in range(d+1)]
    b = [k-a for a in c]
    layers = [1]
    p = [P(1),P(t)]
    for i in range(1,d+1):
        a, rem = divmod(layers[-1]*b[i-1], c[i])
        assert rem == 0
        layers.append(a)
        p.append(P(t)*p[-1]-c[i]*b[i-1]*p[-2])
    n=sum(layers)
    u=[p[i].mul_ground(sp.Rational(1,prod(b[:i]))) for i in range(d+1)]
    F=p[-1]
    fs=[f for f,m in F.factor_list()[1]]
    roots=[ab for ab,m in reversed(F.intervals(eps=sp.Rational(1,S))) if m==1]
    assert len(roots)==d+1
    print("\n(d,k,c,n):",d,k,c,n,flush=True)

    def coordinates(ab):
        a,beta=ab
        T=int(sp.floor(S*a)),int(sp.ceiling(S*beta))
        U=[(S,S),(T[0]//k,ceildiv(T[1],k))]
        for i in range(1,d):
            lo,hi=mul(T,U[-1])
            x,y=U[-2]
            U.append(((lo-S*c[i]*y)//(S*b[i]),
                      ceildiv(hi-S*c[i]*x,S*b[i])))
        return U
    U=[coordinates(ab) for ab in roots]
    def factor_at(ab):
        a,beta=ab
        return next(f for f in fs if f.eval(a)*f.eval(beta)<=0)
    def integer_bracket(ab,scale):
        return int(sp.floor(scale*ab[0])),int(sp.ceiling(scale*ab[1]))
    f1=factor_at(roots[1])
    print("theta1 factor:",f1.as_expr(),"1000*theta1 bounds:",integer_bracket(roots[1],1000))
    def D(i,j):
        a,beta=U[1][i]
        x,y=U[1][j]
        return i*i*(S-y)-j*j*(S-a),i*i*(S-x)-j*j*(S-beta)
    for i in range(d//2+1,d-1):
        V=[D(i,j) for j in (d-1,d)]
        if all(a>0 for a,h in V):
            if f1.degree()==1:
                theta=-f1.TC()/f1.LC()
                print("winner",i,"exact D pair:",
                      [i*i*(1-u[j].eval(theta))-j*j*(1-u[i].eval(theta))
                       for j in (d-1,d)])
            else:
                print("winner",i,"1000*D pair bounds:",
                      [(1000*a//S,ceildiv(1000*h,S)) for a,h in V])

    # In Q[t]/f the rank is n / sum_i k_i u_i(t)^2. A nonconstant
    # reduced representative cannot be rational at any root of f.
    ranks={}
    for f in fs:
        w=sum((a*(v.rem(f)**2) for a,v in zip(layers,u)),P(0)).rem(f)
        ranks[f]=(n*w.invert(f)).rem(f)
    bad=[]
    for j,ab in enumerate(roots):
        f=factor_at(ab)
        m=ranks[f]
        if m.degree()==0 and m.TC().q==1:
            continue
        uw=U[j]
        lower=sum(a*(0 if x<=0<=y else min(x*x,y*y)) for a,(x,y) in zip(layers,uw))
        upper=sum(a*max(x*x,y*y) for a,(x,y) in zip(layers,uw))
        bad.append((j,f,m,n*S*S//upper,ceildiv(n*S*S,lower)))
    print("m1:",ranks[f1].as_expr(),"nonintegral multiplicity indices:",[v[0] for v in bad])
    if bad:
        j,f,m,L,H=bad[0]
        print("first obstruction: j =",j,"factor =",f.as_expr(),
              "1000*theta_j bounds =",integer_bracket(roots[j],1000),
              "m_j bounds =",(L,H),"rank expression =",m.as_expr())

    # Krein signs are those of sum_l k_l u_l(i)u_l(j)u_l(h).
    # All enclosures below are integers scaled by S^3.
    neg=[]
    uncertain=0
    for i,j,h in combinations_with_replacement(range(d+1),3):
        if (i+j+h)%2:  # vanishes by reversal
            continue
        lsum=hsum=0
        for a,x,y,z in zip(layers,U[i],U[j],U[h]):
            lo,hi=mul(mul(x,y),z)
            lsum+=a*lo
            hsum+=a*hi
        if hsum<0:
            neg.append((i,j,h,1000*lsum//S**3,ceildiv(1000*hsum,S**3)))
        elif lsum<0:
            uncertain+=1
    print("strictly negative Krein triples:",len(neg),
          "first witness (i,j,h, bounds on 1000*sum):",neg[:1],
          "remaining zero-straddling triples:",uncertain,flush=True)

for a in [(10,8,(0,1,1,1,1)),*survivors]:
    analyze(*a)

A=[79,185,4710,3071,12468,8485,30860,21776]
W=[0,5,348,237,2399,990,7379,2950]
I=[0,5,348,237,2407,1019,9310,4267]
print("\nTotals: arrays, formal winning arrays, winning index instances, interior tests:",
      sum(A),sum(W),sum(I),sum(a*((d-1)//2-1) for d,a in enumerate(A,9)))
```
