```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, permutations, product
from math import gcd, isqrt
from time import monotonic
from threading import Timer
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

start = monotonic()
def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b
def mask(I):
    return sum(1 << i for i in I)
def prim(v):
    g = reduce(gcd, v)
    if next(x for x in v if x) < 0: g = -g
    return tuple(x//g for x in v)
def rawcross(u,v):
    a,b,c=u; x,y,z=v
    return b*z-c*y,c*x-a*z,a*y-b*x
def rflats(A):
    out={}
    for i,j in combinations(range(len(A)),2):
        k=prim(rawcross(A[i],A[j]))
        out[k]=out.get(k,0)|(1<<i)|(1<<j)
    return list(out.values())
def profile(F):
    return tuple(sorted(Counter(L.bit_count() for L in F).items()))
def data(F,n):
    h=profile(F)
    assert sum(m*(m-1)*k for m,k in h)==n*(n-1)
    w=sum((m-1)*k for m,k in h)
    sim=sum((3-m)*k for m,k in h)==3
    disc=(n-1)**2-4*(w-n+1)
    ab=None
    if disc>=0 and isqrt(disc)**2==disc and (n-1-isqrt(disc))%2==0:
        a=(n-1-isqrt(disc))//2
        ab=(a,n-1-a)
    return sim,ab,h

# Real projective geometry over Q(sqrt(d)); conjugate normalization makes
# the first nonzero coordinate rational and positive.
Z=(0,0)
def mul(x,y,d):
    a,b=x; c,e=y
    return a*c+d*b*e,a*e+b*c
def sub(x,y):
    return x[0]-y[0],x[1]-y[1]
def canon(v,d):
    a,b=next(x for x in v if x!=Z)
    w=[mul(x,(a,-b),d) for x in v]
    g=reduce(gcd,(k for x in w for k in x))
    if next(x for x in w if x!=Z)[0]<0: g=-g
    return tuple((a//g,b//g) for a,b in w)
def cross(u,v,d):
    return canon([sub(mul(u[i],v[j],d),mul(u[j],v[i],d))
                  for i,j in ((1,2),(2,0),(0,1))],d)
def sdot(u,v,d):
    a,b=map(sum,zip(*(mul(x,y,d) for x,y in zip(u,v))))
    z=(a if a*a>d*b*b else b) if a*b<0 else (a or b)
    return (z>0)-(z<0)
def geometry(A,d):
    D={}
    for i,j in combinations(range(len(A)),2):
        k=cross(A[i],A[j],d)
        D[k]=D.get(k,0)|(1<<i)|(1<<j)
    return D
def lift(A):
    return [tuple((a,0) for a in v) for v in A]

def chambers(A,d,p,R,B,label):
    D=geometry(A,d); F=list(D.values()); n=len(A); U=(1<<n)-1
    sim,ab,h=data(F,n)
    assert sim and sorted(ab)==sorted((len(R),len(B)))
    for L in F:
        t=[(L&X).bit_count() for X in (1<<p,mask(R),mask(B))]
        assert t.count(0)==1 and 1 in t
    topes=set(); eligible=set()
    for v,L in D.items():
        sv=[sdot(v,u,d) for u in A]
        assert mask(i for i,s in enumerate(sv) if not s)==L
        fixed=mask(i for i,s in enumerate(sv) if s<0)
        for j in bits(L):
            w=cross(v,A[j],d)
            side=L^(1<<j)
            sw={i:sdot(w,A[i],d) for i in bits(side)}
            assert all(sw.values())
            neg=mask(i for i,s in sw.items() if s<0)
            for x in (neg,neg^side):
                for y in (0,1<<j):
                    t=fixed|x|y
                    # Signs at v + eps*(+/-w) + eps^2*(+/-A[j])
                    # and at its antipode are exact interior witnesses.
                    topes.update((t,U^t))
                    if L.bit_count()==2: eligible.update((t,U^t))
    a,b=ab
    assert len(topes)==2*(a+1)*(b+1)
    assert len(eligible)==8*dict(h)[2]
    assert all(sum((t^(1<<j)) in topes for j in range(n))==3 for t in topes)
    target=Counter(x+y+z for x in range(2) for y in range(a+1) for z in range(b+1))
    first=Counter(); winners=[]
    for t in sorted(eligible):
        H=Counter((t^u).bit_count() for u in topes)
        assert H[2]==5
        if H==target: winners.append(t)
        else: first[next(i for i in range(n+1) if H[i]!=target[i])]+=1
    print("BASE TEST",label,"roots",ab,"central regions",len(topes),
          "one-ordinary-corner",len(eligible),"matching",len(winners),
          "least matching mask",min(winners,default=None),
          "first mismatch degree among eligible",sorted(first.items()),flush=True)
    if not winners:
        print("COUNTEREXAMPLE d,normals,singleton,R,B:",d,A,p,R,B,flush=True)

def polygon(m,steps,infinity):
    d=2 if m==8 else 3
    q=m//4
    xy=[((2,0),Z),((0,1),(0,1))] if m==8 else [
        ((2,0),Z),((0,1),(1,0)),((1,0),(0,1))]
    V=[]
    for k in range(4):
        V.extend((x,y,(2,0)) for x,y in xy)
        xy=[((-y[0],-y[1]),x) for x,y in xy]
    A=[]
    for k in range(m):
        i=k//2
        v=V[i] if k%2==0 else tuple((a+c,b+e) for (a,b),(c,e) in zip(V[i],V[(i+1)%m]))
        A.append(cross((Z,Z,(1,0)),v,d))
    reps=[0,1]
    for step in steps:
        reps.append(len(A))
        A.extend(cross(V[i],V[(i+step)%m],d) for i in range(m))
    if infinity: reps.append(len(A)); A.append((Z,Z,(1,0)))
    assert len(set(A))==len(A)
    return A,d,reps

# Positive control in the same range: twelve symmetry axes, then twelve
# sides in cyclic order. This also calibrates the central/projective factor.
ctrl,d,_=polygon(12,[1],False)
chambers(ctrl,d,0,list(range(1,12)),list(range(12,24)),"regular dodecagon")

def fixedcolor(F,n,p):
    vs={}
    for v,L in enumerate((L for L in F if L>>p&1),1):
        vs.update((i,v) for i in bits(L^(1<<p)))
    assert len(vs)==n-1
    with Solver(name='g4') as S:
        S.add_clause([1])
        for L in F:
            if L>>p&1 or L.bit_count()!=2: continue
            c=[vs[i] for i in bits(L)]
            S.add_clause(c); S.add_clause([-i for i in c])
        if not S.solve(): return 'ordinary-UNSAT',None
        for L in F:
            if L>>p&1 or L.bit_count()==2: continue
            c=[vs[i] for i in bits(L)]
            S.add_clause(c); S.add_clause([-i for i in c])
            for q in combinations(c,4):
                for t in combinations(q,2):
                    S.add_clause([-i if i in t else i for i in q])
        if not S.solve(): return 'full-UNSAT',None
        M=set(S.get_model())
        return 'nice',([i for i,v in vs.items() if v in M],[i for i,v in vs.items() if v not in M])

# Expand the exact-coordinate catalogue search to tetrahedrally symmetric
# rational arrangements: arbitrary unions of signed cyclic coordinate orbits
# of ALL primitive triples in [-4,4]^3, not just individual symmetric seeds.
def tetorbit(u):
    return tuple(sorted({prim(tuple(s[i]*u[(i+k)%3] for i in range(3)))
                         for s in product((-1,1),repeat=3) for k in range(3)}))
os={}
for u in product(range(-4,5),repeat=3):
    if gcd(*u)==1 and u not in os:
        O=tetorbit(u)
        for v in O: os[v]=O
oo=sorted(set(os.values()),key=lambda o:(len(o),o))
A=[v for O in oo for v in O]
D=rflats(A)
off=0; ims=[]
for O in oo:
    ims.append(((1<<len(O))-1)<<off); off+=len(O)
cls=Counter(tuple((L&K).bit_count() for K in ims) for L in D)
mat=np.array(list(cls),dtype=np.int16).T.copy()
wt=np.array(list(cls.values()),dtype=np.int32)
score=np.array([0,0]+[3-i for i in range(2,len(A)+1)],dtype=np.int16)
count=Counter(); outcomes=defaultdict(Counter)
def scan(i,n,U,v):
    if n>=20:
        count['tested']+=1
        if int(score[v]@wt)==3:
            lines=[A[j] for j in bits(U)]
            F=rflats(lines); sim,ab,h=data(F,n); assert sim
            if ab is None: count['nonsplit']+=1
            elif min(ab)<7: count['small']+=1
            elif any(all(L&M for M in F) for L in F): count['modular']+=1
            else:
                count['tested nonmodular']+=1
                C=Counter()
                for p in range(n):
                    status,cert=fixedcolor(F,n,p)
                    C[status]+=1
                    if cert:
                        chambers(lift(lines),2,p,*cert,("tetrahedral",lines))
                outcomes[n,ab,h][tuple(sorted(C.items()))]+=1
    for j in range(i,len(oo)):
        s=len(oo[j])
        if n+s>31: break
        scan(j+1,n+s,U|ims[j],v+mat[j])
scan(0,0,0,np.zeros(len(wt),dtype=np.int16))
print("tetrahedral orbit sizes",sorted(Counter(map(len,oo)).items()),
      "sieve",dict(count),flush=True)
for k,v in sorted(outcomes.items()): print("tetrahedral profile",k,dict(v),flush=True)

# Now drop ALL symmetry requirements on the support. Symmetry is used only
# to select representatives for its singleton in each specified ambient set.
def ambient(A,d,reps,label):
    F=list(geometry(A,d).values()); n=len(A)
    R=lambda i:i+1
    B=lambda i:n+i+1
    K=lambda i:2*n+i+1
    print("ambient",label,"n",n,"host profile",profile(F),"singleton reps",reps,flush=True)
    for p in reps:
        if monotonic()-start>266:
            print("time limit: remaining singletons untested",label,p,flush=True); return
        rest=[i for i in range(n) if i!=p]
        C=[[K(p)],[-R(p)],[-B(p)]]
        for j,i in enumerate(rest):
            C.extend(([-R(i),-B(i)],[-K(i),R(i),B(i)],[-R(i),K(i)],[-B(i),K(i)],
                      [-B(i)]+[K(k) for k in rest[:j]]))
        for L in F:
            if L>>p&1:
                for i,j in combinations(bits(L^(1<<p)),2):
                    C.extend(([-R(i),-B(j)],[-B(i),-R(j)]))
            else:
                for i,j in combinations(bits(L),2):
                    T=list(bits(L^(1<<i)^(1<<j)))
                    C.extend(([-R(i),-R(j)]+[B(k) for k in T],
                              [-B(i),-B(j)]+[R(k) for k in T]))
                    for k,l in combinations(T,2):
                        C.append([-R(i),-R(j),-B(k),-B(l)])
        top=3*n
        for vs,b,fn in [([K(i) for i in rest],19,CardEnc.atleast),
                        ([R(i) for i in rest],7,CardEnc.atleast),
                        ([B(i) for i in rest],7,CardEnc.atleast)]+(
                        [([K(i) for i in rest],30,CardEnc.atmost)] if n>31 else []):
            enc=fn(vs,bound=b,top_id=top)
            top=max(top,enc.nv); C.extend(enc.clauses)
        # Exclude modular supports before enumeration. For a modular flat
        # of size m, w2=(m-1)+m(n-m), so its two roots are m-1 and n-m.
        # With both roots >=7 only host flats of size >=8 can be modular.
        large=[L for L in F if L.bit_count()>=8]
        if large:
            active={}
            for M in F:
                top+=1; t=active[M]=top
                for i,j in combinations(bits(M),2): C.append([-K(i),-K(j),t])
                for i in bits(M): C.append([-t]+[K(k) for k in bits(M^(1<<i))])
            for L in large:
                witnesses=[]
                for M in F:
                    if L==M: continue
                    I=L&M
                    if not I: witnesses.append(active[M]); continue
                    assert I.bit_count()==1
                    top+=1; witnesses.append(top)
                    C.extend(([-top,active[M]],[-top,-K(I.bit_length()-1)]))
                C.append([-active[L]]+witnesses)
        ct=Counter(); completion='exhausted'
        with Solver(name='g4',bootstrap_with=C) as S:
            while True:
                left=267-(monotonic()-start)
                if left<=0:
                    completion='unfinished: deadline'; break
                timer=Timer(min(left,12),S.interrupt)
                timer.start()
                try: result=S.solve_limited(expect_interrupt=True)
                finally: timer.cancel(); timer.join()
                if result is None:
                    completion='unfinished: interruption'; break
                if not result: break
                M=set(S.get_model())
                U=mask(i for i in range(n) if K(i) in M)
                r=mask(i for i in rest if R(i) in M); b=U^r^(1<<p)
                flats=[L&U for L in F if (L&U).bit_count()>=2]
                for L in flats:
                    t=[(L&X).bit_count() for X in (1<<p,r,b)]
                    assert t.count(0)==1 and 1 in t
                sim,ab,h=data(flats,U.bit_count())
                assert tuple(sorted((r.bit_count(),b.bit_count())))==ab
                assert not any(all(L&J for J in flats) for L in flats)
                ct[U.bit_count(),sim]+=1
                if sim:
                    ix=list(bits(U))
                    chambers([A[i] for i in ix],d,ix.index(p),
                             [ix.index(i) for i in bits(r)],[ix.index(i) for i in bits(b)],
                             (label,ix))
                S.add_clause([-K(i) if U>>i&1 else K(i) for i in range(n)])
        print("  singleton",p,completion,"nice nonmodular supports (n,simplicial)",
              sorted(ct.items()),flush=True)

def grid(kind,seeds):
    A=[]; reps=[]
    for seed in seeds:
        O={prim(seed)}; todo=list(O)
        while todo:
            a,b,c=todo.pop()
            for v in ((-b,a,c) if kind==4 else (a-b,a,c),(b,a,c)):
                w=prim(v)
                if w not in O: O.add(w); todo.append(w)
        reps.append(len(A)); A.extend(sorted(O))
    assert len(A)==len(set(A))
    return lift(A),2,reps
ambient(*grid(6,[(0,0,1)]+[(1,0,c) for c in range(4)]+[(1,-1,c) for c in range(2)]),
        "triangular 31")
ambient(*grid(4,[(2,1,1),(0,0,1),(1,0,0),(1,0,1),(1,0,3),(1,1,0),(1,1,2)]),
        "square 25")
ambient(*polygon(8,[1,3],True),"octagon 25")
ambient(*polygon(12,[4,5],True),"dodecagon 37")

cube=sorted({prim(v) for v in product(range(-2,3),repeat=3) if gcd(*v)==1})
types={}
for i,v in enumerate(cube): types.setdefault(tuple(sorted(map(abs,v))),i)
ambient(lift(cube),2,list(types.values()),"all primitive normals of height <=2")
```
