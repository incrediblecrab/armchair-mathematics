```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from fractions import Fraction
from random import Random
import sympy as sp

# Amplify the collision that failed joint stability. Compare both nestings
# of A = left-ineligible labels and B = right-eligible labels in group 0.
seed = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
def support(nesting):
    return ((1,5),(2,4),(2,5) if nesting=="B<A" else (1,4),(5,7),(1,7),(1,8))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
for nesting in ("B<A","A<B"):
    assert not any(cross(e,f) for e,f in combinations(support(nesting),2))

@lru_cache(maxsize=60000)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def sizes(nesting,p):
    g,u,v,n1,l,w=p
    return (g+u+v,n1,l+w), (u+v if nesting=="B<A" else u), (u if nesting=="B<A" else u+v)

def collision_row(nesting,p,h,k0,k2):
    N,A,B=sizes(nesting,p)
    n,n1,n2=N
    d=[N[i-1]-h[i] for i in range(3)]
    b0=n-A+d[0]; b2=p[4]+d[2]
    two2=[sum(C(p[5],u)*C(p[4],t-u)*C(b2+u,k2)
              for u in range(max(0,t-p[4]),min(t,p[5])+1)) for t in range(n2+1)]
    f=[0]*(B+1)
    for t in range(max(0,-d[0]),min(n,n2-d[0])+1):
        # t twos at group 0, s of them in B. For fixed s the right
        # coefficient q chooses q forced zeros among the B-s survivors.
        twos={}
        for s in range(max(0,t-n+B),min(B,t)+1):
            if A<=B:
                ways=C(n-B,t-s)*sum(C(A,u)*C(B-A,s-u)*C(b0+u,k0)
                        for u in range(max(0,s-B+A),min(A,s)+1))
            else:
                ways=C(B,s)*sum(C(A-B,u)*C(n-A,t-s-u)*C(b0+s+u,k0)
                        for u in range(max(0,t-s-n+A),min(A-B,t-s)+1))
            if ways:twos[s]=ways
        if not twos:continue
        z2=d[0]+t
        rest2=[two2[v]*C(n2-v,z2) for v in range(n2-z2+1)]
        # z zeros at group 0 determines t1; t determines z2. Sum out t2.
        path={}
        for z in range(max(0,d[1]),min(n-t,n1+d[1])+1):
            t1=z-d[1]
            ways=C(n1,t1)*sum(C(n1-t1,d[2]+v)*rest2[v]
                    for v in range(max(0,-d[2]),min(n2-z2,n1-t1-d[2])+1))
            if ways:path[z]=ways
        if not path:continue
        for q in range(min(B-min(twos),max(path))+1):
            w=sum(v*C(B-s,q) for s,v in twos.items())
            f[q]+=w*sum(v*C(n-t-q,z-q) for z,v in path.items() if z>=q)
    while f and not f[-1]:f.pop()
    return f

V=sp.symbols("a0 a1 a2 x0 x1 x2")
@lru_cache(None)
def diagonal(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return V[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return diagonal(tuple(sorted((a,b))))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))

def direct(nesting,p):
    base=2*sum(p)+3
    units=[base**i for i in range(6)]
    F={0:1}
    for e,m in zip(support(nesting),p):
        n,d=sp.fraction(diagonal(e))
        assert d==sp.prod(v for v,f in zip(V,seed) if cross(e,f))
        terms=[(sum(a*b for a,b in zip(u,units)),int(c)) for u,c in sp.Poly(n,*V).terms()]
        for _ in range(m):
            G=defaultdict(int)
            for u,c in F.items():
                for v,w in terms:G[u+v]+=c*w
            F=G
    return F,base,units

stats=Counter(); best={}; newton=None
def check(nesting,p,h,k0,k2,f):
    global newton
    if not f:return
    assert min(f)>0
    N,A,B=sizes(nesting,p)
    E=tuple(N[i]+h[i-1]-h[(i+1)%3] for i in range(3))
    den=tuple(sum(m for e,m in zip(support(nesting),p) if cross(e,g)) for g in seed)
    n=len(f)-1;stats[nesting,"nonempty rows"]+=1
    for q in range(1,n):
        L,M,R=f[q-1:q+2]
        stats[nesting,"triples"]+=1
        z,w=M*M,L*R
        if nesting not in best or z*best[nesting][1]<w*best[nesting][0]:
            ctr=tuple(a-b for a,b in zip((E[0]+k0,E[1]+q,E[2]+k2,*h),den))
            best[nesting]=(z,w,p,ctr,(L,M,R))
        if z<w:
            print("VIOLATION seed,support,powers,36-direction center and triple:",
                  seed,support(nesting),*best[nesting][2:],flush=True)
            raise SystemExit
        if z*q*(n-q)<w*(q+1)*(n-q+1):
            stats[nesting,"Newton failures"]+=1
            if newton is None:newton=(nesting,p,h,k0,k2,q,f)

rng=Random(110117)
for nesting in ("B<A","A<B"):
    p=(1,1,2,3,2,3)
    F,base,units=direct(nesting,p)
    N,_,_=sizes(nesting,p)
    roots={u-u//units[1]%base*units[1] for u in F}
    for root in sorted(roots):
        a=tuple(root//s%base for s in units);h=a[3:]
        E=tuple(N[i]+h[i-1]-h[(i+1)%3] for i in range(3))
        k0,k2=a[0]-E[0],a[2]-E[2]
        f=collision_row(nesting,p,h,k0,k2)
        assert [F.get(root+i*units[1],0) for i in range(base)]==[
            f[i-E[1]] if E[1]<=i<E[1]+len(f) else 0 for i in range(base)]
        check(nesting,p,h,k0,k2,f)
    print(nesting,"independent Ptolemy comparison passed for all",len(roots),"rows",flush=True)

for nesting in ("B<A","A<B"):
    for p in [(2,9,13,16,5,14),(7,13,2,19,14,9),(1,2,27,15,26,6),
              (3,22,12,23,4,24),(5,17,20,30,18,16),(2,31,9,37,8,27)]:
        N,A,B=sizes(nesting,p)
        for rep in range(115):
            z=[];t=[];a_twos=[]
            for i,n in enumerate(N):
                eligible=(A,0,p[5])[i]
                states=[None]*n
                u=rng.randrange(n+1);v=rng.randrange(n-u+1)
                if rep%4==0:u,v=v,u
                if rep%4==1:v=min(v,rng.randrange(4))
                if rep%4==2:u=min(u,rng.randrange(4))
                states[:]=[0]*u+[2]*v+[1]*(n-u-v);rng.shuffle(states)
                z.append(u);t.append(v);a_twos.append(states[:eligible].count(2))
            h=tuple(N[i-1]-z[i-1]+t[i] for i in range(3))
            o0=N[0]-A+N[2]-h[0]+a_twos[0]
            o2=p[4]+N[1]-h[2]+a_twos[2]
            assert min(o0,o2)>=0
            for k0,k2 in {(rng.randrange(o0+1),rng.randrange(o2+1)),
                          (max(0,o0-rng.randrange(3)),max(0,o2-rng.randrange(3)))}:
                f=collision_row(nesting,p,h,k0,k2)
                assert f
                check(nesting,p,h,k0,k2,f)
print("Exact collision free-right tests:",dict(stats))
for k,(z,w,p,ctr,triple) in best.items():
    print(k,"minimum M^2/LR",Fraction(z,w),"ordered support,powers,36-center,triple",
          support(k),p,ctr,triple)
print("First Newton obstruction, if any (not itself a counterexample):",newton)
```
