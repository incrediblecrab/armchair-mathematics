```python
from fractions import Fraction as F
from math import gcd, lcm, prod, isqrt
from itertools import product
from functools import cache
from collections import Counter, defaultdict
from sympy import factorint, primerange

cases = [
 ((0,18,25,26,27,50), F(450,17), F(-60,17), (0,18,27), (0,3,4)),
 ((0,3,5,27,30,35), F(-45), F(-60), (0,3,5), (0,5,9)),
 ((0,16,17,18,25,50), F(50,3), F(-10,3), (0,17,18), (0,17,81)),
 ((0,10,15,18,25,42), F(150,7), F(-60,7), (0,10,25), (0,35,36)),
 ((0,2,9,10,27,34), F(18), F(-12), (0,2,27), (0,2499,2500))]

def sqrtq(q):
    q=F(q)
    if q<0: return None
    a,b=isqrt(q.numerator),isqrt(q.denominator)
    return F(a,b) if a*a==q.numerator and b*b==q.denominator else None

@cache
def sf(n):
    assert n>0
    return prod(int(p) for p,e in factorint(n).items() if e%2)

def divs_rad(n):
    ds=[1]
    for p in factorint(abs(n)):
        ds += [a*int(p) for a in ds]
    return ds

def valunit(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p; v+=1
    return v,n

def cl(n,p):
    v,u=valunit(n,p)
    return v%2,(u%8 if p==2 else pow(u%p,(p-1)//2,p))

def local(roots,p):
    # Near one root the other two squareclasses are constant, so the
    # product-square condition determines the third, even at the root.
    dif=[b-a for i,a in enumerate(roots) for b in roots[i+1:]]
    k=3 if p==2 else 1
    M=max(valunit(z,p)[0] for z in dif)
    near=p**(M+k)
    images={((0,1),(0,1))}
    branch=[]
    for i,e in enumerate(roots):
        d=[e-r for r in roots]
        d[i]=prod(t for t in d if t)
        branch.append((cl(d[0],p),cl(d[1],p)))
    images.update(branch)
    def insert(d):
        if cl(prod(d),p)==(0,1):
            images.add((cl(d[0],p),cl(d[1],p)))
    for n in range(p**(M+2*k-1)):
        d=[n-e for e in roots]
        if all(t%near for t in d):
            insert(d)
    # A nonintegral x must have even valuation. Only v_2(x)=-2
    # can differ from the trivial image.
    if p==2:
        for u in (1,3,5,7):
            insert([u-4*e for e in roots])
    return images

def descent(roots):
    x,y,z=roots
    ds=[divs_rad(prod(a-b for b in roots if a!=b)) for a in roots]
    classes={(u,sg*v) for u in ds[0] for v in ds[1] for sg in (-1,1)
             if sf(u*v) in ds[2]}
    counts=[("real/support",len(classes))]
    for p in sorted(factorint(2*(y-x)*(z-x)*(z-y))):
        I=local(roots,int(p))
        classes={c for c in classes if tuple(cl(a,int(p)) for a in c) in I}
        counts.append((int(p),len(I),len(classes)))
    return counts,classes

def add(P,Q,roots):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        a,b,c=roots
        m=((x-a)*(x-b)+(x-a)*(x-c)+(x-b)*(x-c))/(2*y)
    else:
        m=(w-y)/(z-x)
    v=m*m+sum(roots)-x-z
    return v,m*(x-v)-y

def tors(roots,P):
    basis=[(F(e),F(0)) for e in roots]+[P]
    group={None}
    for G in basis:
        old=group.copy()
        for Q in old:
            R=add(Q,G,roots)
            while R not in group:
                group.add(R)
                R=add(R,G,roots)
    assert len(group)==8
    for Q in list(group):
        if Q is None or not Q[1]: continue
        x,y=Q
        rs=[sqrtq(x-e) for e in roots]
        if None in rs: continue
        for signs in product((-1,1),repeat=3):
            a,b,c=[s*r for s,r in zip(signs,rs)]
            if a*b*c!=-y: continue
            t=a*b+a*c+b*c
            H=(x+t,-y-(a+b+c)*t)
            assert add(H,H,roots)==Q
            group.add(H)
    orders=[]
    for p in primerange(5,100):
        if len(set(e%p for e in roots))!=3: continue
        order=1+sum(sum(1 for v in range(p) if (v*v-prod(n-e for e in roots))%p==0)
                    for n in range(p))
        orders.append((p,order))
        if gcd(*(v for p,v in orders))==len(group): break
    return group,orders

def transport(S,X,c):
    ds=[1/(c+s) for s in S]
    lo=min(ds)
    L=lcm(*((v-lo).denominator for v in ds))
    D=F(L,gcd(*(int(L*(v-lo)) for v in ds)))
    E=-D*lo
    T=tuple(sorted(int(D*v+E) for v in ds))
    assert tuple(sorted(D*v+E for v in ds))==T and gcd(*T)==1
    Z={D/(x-c)-E for x in X if x!=c}|{-E}
    return D,E,T,Z

def score(T,Z):
    hist=Counter(); best=None; masks=set()
    for b in range(1,56//max(T)+1):
        for g in (b,-b):
            for h in range(-min(0,g*max(T)),57-max(0,g*max(T))):
                J=tuple(sorted(h+g*t for t in T))
                masks.add(J)
                for z in Z:
                    R=g*z-h; A,B=R.numerator,R.denominator
                    V=[A+B*j for j in J]
                    if min(V)<0: continue
                    d=sf(max(V))
                    a,q=d*A,d*B
                    H=tuple(j for j in range(57) if a+q*j>=0 and isqrt(a+q*j)**2==a+q*j)
                    if set(J)<=set(H):
                        hist[len(H)]+=1
                        if best is None or len(H)>best[0]: best=(len(H),a,q,H,J)
    return masks,hist,best

all_masks=set()
for S,h,m,reps,roots in cases:
    counts,classes=descent(roots)
    R=[((s-h-m)/(s-h+m))**2 for s in reps]
    k=1/prod(1-v for v in R)
    er=sorted(k*v for v in R)
    scale=F(roots[1],er[1]-er[0])
    lam=sqrtq(scale)
    assert lam and tuple(scale*(v-er[0]) for v in er)==roots
    P=(scale*(k-er[0]),lam**3*k)
    G,orders=tors(roots,P)
    print("S",S,"E roots",roots,"local descent",counts,"survivors",sorted(classes),
          "torsion found",len(G),"good reductions",orders)
    if len(classes)!=4 or gcd(*(b for p,b in orders))!=len(G):
        print("not certified by this calculation")
        continue
    # The split 2-descent embeds E(Q)/2E(Q) into the tested squareclass
    # pairs; full 2-torsion forces dimension at least 2. Hence rank zero.
    U={h-m}
    for Q in G-{None}:
        v=sqrtq((Q[0]/scale+er[0])/k)
        if v is not None:
            U.update(h+m*(1+z)/(1-z) for z in {v,-v} if z!=1)
    X={-u for u in U if sqrtq(prod(u-s for s in S)) is not None}
    assert all(-F(s) in X for s in S)
    C=sorted(x for x in X if -x not in S)
    print("certified finite nonbranch x",list(map(str,C)))
    for c in C:
        D,E,T,Z=transport(S,X,c)
        if max(T)>56:
            print(" c",str(c),"primitive span",max(T),"too wide")
            continue
        assert all(sqrtq(prod(z+t for t in T)) is not None for z in Z)
        masks,hist,best=score(T,Z)
        all_masks.update(masks)
        print(" c,D,E",*[str(v) for v in (c,D,E)],"T",T,"Z",list(map(str,sorted(Z))),
              "placements",len(masks),"six-hit histogram",dict(hist),"best",best)
print("distinct certified six-index placements tested (reflected sources redundant)",len(all_masks))
```
