```python
from fractions import Fraction as F
from itertools import combinations
from math import gcd, prod
from random import Random
from sympy import factorint, primerange

# Each entry has a certified Jacobian rank bound of one from turn 13.
# Base IDs refer to the exhaustive 21-base list, not the random mask sample.
targets = [
 ((0,2,9,11,42,44),(16,17,18,19)), ((0,5,22,23,45,50),(4,5,7)),
 ((0,3,6,25,30,52),(10,11,12)), ((0,3,8,13,15,25),(0,1)),
 ((0,3,12,19,36,40),(3,20)), ((0,1,3,7,14,17),(14,)),
 ((0,2,3,9,14,20),(2,)), ((0,2,8,11,18,23),(15,)),
 ((0,2,3,10,13,23),(13,)), ((0,1,5,12,19,24),(9,)),
 ((0,1,14,20,23,27),(8,)), ((0,3,10,18,21,28),(6,)),
 ((0,1,6,18,23,28),(4,5)), ((0,1,10,17,27,28),(6,7)),
 ((0,3,8,13,20,28),(0,1)), ((0,1,2,6,10,17),(11,)),
 ((0,1,4,11,12,17),(3,)), ((0,2,6,7,16,19),(20,)),
 ((0,1,12,18,19,21),(2,)), ((0,2,6,9,11,21),(18,)),
 ((0,1,3,9,22,24),(14,)), ((0,1,7,12,13,24),(4,)),
 ((0,3,4,6,18,25),(11,)), ((0,2,3,10,24,27),(9,)),
 ((0,2,13,16,22,27),(5,)), ((0,2,13,20,23,27),(8,)),
 ((0,3,10,15,22,27),(15,)), ((0,2,3,13,23,28),(13,)),
 ((0,2,9,11,42,51),(16,17,18,19)), ((0,3,6,25,52,55),(10,11,12))
]

def model(I):
    K = prod(I[1:])
    raw = sorted(-K//i for i in I[1:])
    r = raw[0]
    h = prod(int(p)**(int(v)//2) for p,v in factorint(gcd(*(z-r for z in raw))).items())
    e = tuple((z-r)//(h*h) for z in raw)
    x0,y0 = F(-r,h*h),F(K*K,h**5)
    assert prod(x0-z for z in e)==y0*y0
    return e,x0,y0

def residue(x,m):
    return x.numerator*pow(x.denominator,-1,m)%m

def forced_disks(e,x0,p):
    # For every finite SIX-HIT slope, X-e_j = (x0-e_j)*(t+i_j)/t.
    # Hence its split Kummer class is that of x0, without any saturation
    # assumption. Continuity supplies the derivative convention at branches.
    squares = {y*y%p for y in range(1,p)}
    def signs(a): return tuple(w%p in squares for w in a)
    anchor = signs([residue(x0,p)-r for r in e])
    out = {None} if all(anchor) else set()
    for x in range(p):
        a = [(x-r)%p for r in e]
        if prod(a)%p not in squares|{0}: continue
        if 0 in a: a[a.index(0)] = prod(w for w in a if w)%p
        if signs(a)==anchor: out.add(x)
    return out

def log_direction(e,x0,y0,p):
    M = p*p
    def trim(a):
        a = [z%M for z in a]
        while a and not a[-1]: a.pop()
        return a
    def add(a,b,sg=1):
        a = list(a)+[0]*max(0,len(b)-len(a))
        for i,z in enumerate(b): a[i]+=sg*z
        return trim(a)
    def mul(a,b):
        if not a or not b: return []
        c = [0]*(len(a)+len(b)-1)
        for i,z in enumerate(a):
            for j,w in enumerate(b): c[i+j]+=z*w
        return trim(c)
    def div(a,b):
        assert b and b[-1]==1
        a = list(a)
        q = [0]*max(0,len(a)-len(b)+1)
        for i in reversed(range(len(q))):
            z = q[i] = a[i+len(b)-1]
            for j,w in enumerate(b): a[i+j]=(a[i+j]-z*w)%M
        return trim(q),trim(a)
    def rem(a,b): return div(a,b)[1]
    def exact(a,b):
        q,r = div(a,b)
        assert not r
        return q
    def inv(a,u):
        a = rem(a,u)+[0,0]
        if len(u)==2:
            return [pow(a[0],-1,M)] if a[0]%p else None
        c,b,_ = u
        s,t = a[:2]
        norm = (s*(s-b*t)+c*t*t)%M
        return trim([z*pow(norm,-1,M) for z in (s-b*t,-t)]) if norm%p else None
    f = [1]
    for r in e: f=mul(f,[-r,1])
    def reduce(u,v):
        if len(u)<=3: return u,rem(v,u)
        w = exact(add(f,mul(v,v),-1),u)
        if len(w)!=3 or not w[-1]%p: return None
        w = trim([t*pow(w[-1],-1,M) for t in w])
        return w,rem([-t for t in v],w)
    def double(D):
        u,v = D
        w = inv(mul([2],v),u)
        if w is None: return None
        k = rem(mul(exact(add(f,mul(v,v),-1),u),w),u)
        return reduce(mul(u,u),add(v,mul(u,k)))
    def join(D,E):
        u,v = D
        h,w = E
        iv = inv(u,h)
        if iv is None: return None
        k = rem(mul(add(w,v,-1),iv),h)
        return reduce(mul(u,h),add(v,mul(u,k)))
    def ev(a,x): return sum(t*pow(x,i,M) for i,t in enumerate(a))%M
    chi = [0]+[-1]*(p-1)
    for i in range(1,p): chi[i*i%p]=1
    d = chi.index(-1)
    N1 = p+1+sum(chi[ev(f,x)%p] for x in range(p))
    N2 = p*p+1+sum(chi[prod((a-r)**2-d*b*b for r in e)%p]
                    for a in range(p) for b in range(p))
    assert (N1*N1+N2)%2==0
    n = (N1*N1+N2)//2-p
    X,Y = residue(x0,M),residue(y0,M)
    jumps = {1:([(-X)%M,1],[Y])}
    k = 1
    while 2*k<=n:
        V=double(jumps[k])
        if V is None: break
        k*=2
        jumps[k]=V
    for a,b in ((1,4),(1,8),(2,8),(4,16)):
        if a in jumps and b in jumps:
            V=join(jumps[a],jumps[b])
            if V is not None: jumps[a+b]=V
    steps=sorted(jumps,reverse=True)
    pts=[]
    for x in range(p):
        val=ev(f,x)
        for y in range(1,p):
            if (y*y-val)%p: continue
            s=(y+p*((val-y*y)//p)*pow(2*y,-1,p))%M
            assert s*s%M==val
            pts.append((x,s))
    if len({x for x,y in pts})<2: return None
    rng=Random(p+e[-1])
    for trial in range(40):
        (a,s),(b,t)=rng.sample(pts,2)
        if a==b: continue
        m=(t-s)*pow(b-a,-1,M)%M
        T=mul([-a,1],[-b,1]),trim([s-m*a,m])
        D,j=T,0
        while j<n:
            for k in steps:
                if k<=n-j:
                    U=join(D,jumps[k])
                    if U is not None: break
            else: break
            D,j=U,j+k
        if j!=n: continue
        du=add(D[0],T[0],-1)
        assert all(z%p==0 for z in du+add(D[1],T[1],-1))
        # T+nP near T: root displacements divided by p, paired with the
        # two differentials dx/(2y), x dx/(2y), give log(nP)/p mod p.
        la=-ev(du,a)//p*pow(2*s*(a-b),-1,p)%p
        lb=-ev(du,b)//p*pow(2*t*(b-a),-1,p)%p
        L,H=(la+lb)%p,(a*la+b*lb)%p
        if not (L or H): return None
        return n,(a,s,b,t),(L,H),H*pow(L,-1,p)%p if L else None
    return None

left=set(range(21))
certs=[]
for I,ids in targets:
    ids=left.intersection(ids)
    if not ids: continue
    e,x0,y0=model(I)
    for p in primerange(7,128):
        if len({t%p for t in e})!=5 or (y0.numerator*y0.denominator*x0.denominator)%p==0: continue
        known={None,residue(x0,p),*[t%p for t in e]}
        disks=forced_disks(e,x0,p)
        assert residue(x0,p) in disks
        if not disks<=known: continue
        cert=log_direction(e,x0,y0,p)
        if cert is None: continue
        n,T,log,zero=cert
        if zero in disks: continue
        # Rank <=1 and a nonzero formal logarithm give an annihilator
        # reducing to (H-L*x)dx/(2y). On a disk where it is nonvanishing
        # its integral is injective (p odd). Every permitted y-disk
        # already has a known point: branch, quintic infinity, or +/-P.
        xs=sorted(-1 if x is None else x for x in disks)
        print("CERT",I,"new base IDs",sorted(ids),"p",p,"#J",n,"T",T,
              "log",log,"differential zero x",zero,"allowed x disks",xs,
              "x0 mod p",residue(x0,p),flush=True)
        left-=ids
        certs.append(I)
        break
    if not left: break
print("certified sextets used",len(certs),"remaining base IDs",sorted(left))
if not left:
    print("All 21 bases and hence all 238 residual 13-hit extensions are excluded.")
    print("No winning 57-term progression can have six distinct square pairs with a common index sum.")
```
