```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt
from sympy import factorint, primerange

extra = {
 (13,6,7):(24986,11001900,23), (19,8,11):(-423200,37670320,51),
 (23,1,2):(-1119456,373173528,205), (23,4,8):(-4477824,2985388224,205),
 (23,2,10):(-103247,27539211,41), (23,7,10):(154744,78116372,15),
 (23,6,11):(165669,75352347,10), (23,7,11):(3961175,8229928080,29),
 (29,3,5):(-35344,1538028,17), (29,3,6):(-107736,2414412,25),
 (29,4,7):(2732409,4681239798,25), (29,1,8):(-40401,2799930,37),
 (29,4,8):(-39204,55440,13), (29,6,8):(-34202223,8914124835,442),
 (29,7,10):(-814088,126960724,57), (29,3,11):(-16006144,41608185696,305),
 (29,6,11):(-14657814,16652720916,245), (29,10,11):(-53341498,18572519532,419)
}

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

def add(P,Q,A,B,p=0):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    z,w = Q
    if x==z:
        if ((y+w)%p if p else y+w)==0: return None
        a,b = 3*x*x+2*(A+B)*x+A*B,2*y
    else:
        a,b = w-y,z-x
    s = a*pow(b,-1,p)%p if p else F(a,b)
    u = s*s-A-B-x-z
    if p: u %= p
    v = s*(x-u)-y
    return (u,v%p if p else v)

def mul(P,k,A,B):
    if k<0: return mul((P[0],-P[1]),-k,A,B)
    R = None
    while k:
        if k&1: R=add(R,P,A,B)
        k//=2
        if k: P=add(P,P,A,B)
    return R

def seedscan(A,B,T):
    ps = sorted(factorint(2*A*B*(B-A)))
    def cls(z):
        m = int(z<0)
        z = abs(z)
        for j,p in enumerate(ps,1):
            while z%p==0:
                z//=p
                m ^= 1<<j
        assert sq(z)
        return m
    basis = {}
    def insert(u,den):
        w = [u,u+A*den,u+B*den]
        for j in range(3):
            if not w[j]: w[j]=w[(j+1)%3]*w[(j+2)%3]
        z = cls(w[0]) | (cls(w[1])<<(len(ps)+1))
        while z:
            k = z.bit_length()-1
            if k not in basis:
                basis[k]=z
                return True
            z ^= basis[k]
        return False
    for P in T:
        if P is not None:
            x=F(P[0])
            insert(x.numerator,x.denominator)
    sf=[1]
    for p in factorint(A*B): sf += [s*p for s in sf]
    c=[]
    for s in sf:
        for m in range(1,isqrt(16384//s)+1):
            z=s*m*m
            for v in range(1,25):
                if gcd(z,v)>1: continue
                den=v*v
                for u in ((z,-z) if A*den<z<B*den else (z,)):
                    f=u*(u+A*den)*(u+B*den)
                    if sq(f): c.append((max(z,den),v,u,isqrt(f)))
    return [(u,y,v) for _,v,u,y in sorted(c) if insert(u,v*v)]

@lru_cache(None)
def masks(p,chi):
    squares={x*x%p for x in range(p)}
    allowed=[int(j==0 or (j in squares)==chi) for j in range(p)]
    return [sum(allowed[(t+j)%p]<<(j+69) for j in range(-69,70)) for t in range(p)]

def possible(m):
    if m.bit_count()<4: return False
    a=b=-1000
    while m:
        u=m&-m
        c=u.bit_length()-1
        if c-a<=13 and a!=69: return True
        a,b=b,c
        m-=u
    return False

@lru_cache(None)
def hitlists(d,p,v):
    a,q=p*p,d*v*v
    allhits=tuple(j for j in range(-69,70) if sq(a+j*q))
    return allhits,tuple(j for j in allhits if a+j*q>0)

D=[d for d in range(1,31) if all(d%(k*k) for k in range(2,isqrt(d)+1))]
counts=Counter()
rankcounts=Counter()
wins=defaultdict(set)
sepwins=defaultdict(set)
newjoins=[]
joincurves=set()
for d in D:
    for K in range(2,12):
        for i in range(1,K):
            A,B=d*i,d*K
            T=[None,(0,0),(-A,0),(-B,0)]
            if sq(A) and sq(B):
                x=isqrt(A*B)
                P=(x,isqrt(x*(x+A)*(x+B)))
                T += [add(P,R,A,B) for R in T]
            raw=seedscan(A,B,T)
            curve=(d,i,K)
            if curve in extra:
                assert not raw
                raw.append(extra[curve])
            rankcounts[len(raw)]+=1
            for P in T:
                counts["torsion points"]+=1
                if P is not None:
                    x=F(P[0])
                    assert not (x>0 and all(sq(z.numerator) and sq(z.denominator)
                                             for z in (x,x+A,x+B)))
            if not raw: continue
            assert len(T)==4  # Thus 2T is trivial on every positive-rank curve here.
            for u,y,v in raw:
                assert gcd(u,v)==1 and y*y==u*(u+A*v*v)*(u+B*v*v)
            r=len(raw)
            active=[(c,((1<<139)-1)^((1<<K)-1))
                    for c in product(range(-32,33,2),repeat=r)
                    if next((k for k in c if k),0)>0]
            counts["distinct nontorsion curve/abscissae tested"]+=len(active)
            if curve in extra: counts["of these from new seeds"]+=len(active)
            for l in primerange(149,337):
                if not active: break
                assert (2*A*B*(B-A))%l
                tables=[]
                for u,y,v in raw:
                    h=pow(v,-1,l) if v%l else 0
                    P=(u*h*h%l,y*h**3%l) if h else None
                    S=add(P,P,A,B,l)
                    tab={0:None}
                    for k in range(2,33,2):
                        R=add(tab[k-2],S,A,B,l)
                        tab[k]=R
                        tab[-k]=None if R is None else (R[0],-R[1]%l)
                    tables.append(tab)
                mask=masks(l,pow(d,(l-1)//2,l)==1)
                inv=pow(d,-1,l)
                keep=[]
                for c,m in active:
                    P=None
                    for k,tab in zip(c,tables): P=add(P,tab[k],A,B,l)
                    if P is not None: m &= mask[P[0]*inv%l]
                    if possible(m): keep.append((c,m))
                active=keep
            counts["surviving modular filter"]+=len(active)
            for c,_ in active:
                P=None
                for k,(u,y,v) in zip(c,raw):
                    P=add(P,mul((F(u,v*v),F(y,v**3)),k,A,B),A,B)
                x=F(P[0])
                assert x>0 and all(sq(z.numerator) and sq(z.denominator)
                                   for z in (x,x+A,x+B))
                p,v=isqrt(x.numerator),isqrt(x.denominator)
                anchor=(d,p,v)
                allhits,pos=hitlists(*anchor)
                assert {0,i,K}<=set(pos)
                starts=set()
                separated=set()
                for e,f,g in zip(pos,pos[1:],pos[2:]):
                    if e==0 or g-e>13: continue
                    ss=range(max(K,g)-69,min(0,e)+1)
                    starts.update(ss)
                    if e>=K or g<=0: separated.update(ss)
                if starts:
                    counts["exact positive joins, curve/abscissae"]+=1
                    joincurves.add(curve)
                    wins[anchor].update(starts)
                    if separated: sepwins[anchor].update(separated)
                    if curve in extra: newjoins.append((curve,c,p,v))
assert rankcounts=={0:498,1:503,2:44}
print("Exact rank distribution:",sorted(rankcounts.items()))
print("Complete coefficient-box sweep:",dict(counts))
print("Curves with a join:",len(joincurves),"joins from the 18 additional seeds:",newjoins)

for label,W in (("distinct starts",wins),("disjoint triple interiors",sepwins)):
    hist=Counter()
    by_d=Counter()
    windows=set()
    for (d,p,v),starts in W.items():
        q=d*v*v
        hits,_=hitlists(d,p,v)
        m=max(sum(s<=j<s+70 for j in hits) for s in starts)
        hist[m]+=1
        by_d[d]=max(by_d[d],m)
        windows.update((q,p*p+s*q) for s in starts)
    wh=Counter()
    top=[]
    for q,a in sorted(windows):
        m=sum(sq(a+j*q) for j in range(70))
        wh[m]+=1
        if m>=13: top.append((m,q,a))
    print(label,"anchors by best score:",sorted(hist.items()))
    print("Maximum by d (0 means no join):",[(d,by_d[d]) for d in D])
    print("Distinct integer windows by exact Q:",sorted(wh.items()))
    print("All ties or wins (score,q,a):",top)
    for m,q,a in top:
        if m>=14 or (q==120 and a==1):
            print("Certificate:",(70,q,a),[(j,isqrt(a+j*q)) for j in range(70) if sq(a+j*q)])
```
