```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import isqrt
import numpy as np
from sympy import Symbol, Poly, cyclotomic_poly, isprime, primitive_root
from pysat.solvers import Solver

# Chords, tangents, symmetry axes, and infinity for a regular m-gon.
# In coordinates (z, conjugate(z), w), a chord ij has normal
# (1, u^(i+j), -u^i-u^j), u=exp(2*pi*i/m); i=j is a tangent.
# An axis k has normal (1,-u^k,0). Everything is real in (x,y,w).
def make_polygon(m):
    def chord(i,j):
        i%=m; j%=m
        if m%2==0 and (i-j)%m==m//2: return ('a',2*i%m)
        return ('c',min(i,j),max(i,j))
    lines=sorted({chord(i,j) for i in range(m) for j in range(i,m)}
                 |{('a',k) for k in range(m)}|{('i',)})
    idx={v:i for i,v in enumerate(lines)}
    def act(v,sgn,t):
        if v[0]=='i': return v
        if v[0]=='a': return ('a',(sgn*v[1]+2*t)%m)
        return chord(sgn*v[1]+t,sgn*v[2]+t)
    def orbits(step,offset):
        U=set(lines); out=[]
        while U:
            a=min(U)
            O={act(a,s,t) for s in (1,-1)
               for t in range(0,m,step)} if offset==0 else {
                   act(a,s,t+(offset if s<0 else 0))
                   for s in (1,-1) for t in range(0,m,step)}
            assert O<=U
            U-=O; out.append(tuple(sorted(idx[v] for v in O)))
        return out
    # Sparse polynomials are lists of signed monomials (sign,exponent).
    one=((1,0),); zero=()
    def row(v):
        if v[0]=='i': return (zero,zero,one)
        if v[0]=='a': return (one,((-1,v[1]),),zero)
        _,i,j=v
        return (one,((1,(i+j)%m),),((-1,i),(-1,j)))
    rows=[row(v) for v in lines]
    p=(10**7//m+1)*m+1
    while not isprime(p): p+=m
    u=pow(int(primitive_root(p)),(p-1)//m,p)
    powers=[pow(u,i,p) for i in range(m)]
    red=[tuple(sum(s*powers[e] for s,e in h)%p for h in v) for v in rows]
    D={}
    for i,j in combinations(range(len(red)),2):
        a,b,c=red[i]; d,e,f=red[j]
        v=((b*f-c*e)%p,(c*d-a*f)%p,(a*e-b*d)%p)
        d=next(x for x in v if x)
        inv=pow(d,-1,p)
        key=tuple(x*inv%p for x in v)
        D[key]=D.get(key,0)|(1<<i)|(1<<j)
    def bits(s):
        while s:
            i=s&-s; yield i.bit_length()-1; s-=i
    X=Symbol('x')
    phi=list(map(int,reversed(Poly(cyclotomic_poly(m,X),X).all_coeffs())))
    deg=len(phi)-1
    def detzero(I,J,K):
        # Certify each incidence found modulo p over Q[u] exactly.
        f=[0]*m
        a,b,c=rows[I],rows[J],rows[K]
        for x,y,z,s in ((0,1,2,1),(1,2,0,1),(2,0,1,1),
                        (0,2,1,-1),(2,1,0,-1),(1,0,2,-1)):
            for h,i in a[x]:
                for k,j in b[y]:
                    for l,t in c[z]: f[(i+j+t)%m]+=s*h*k*l
        for i in range(m-1,deg-1,-1):
            t=f[i]
            if t:
                for j,q in enumerate(phi): f[i-deg+j]-=t*q
        return not any(f)
    for L in D.values():
        it=bits(L); i,j=next(it),next(it)
        assert all(detzero(i,j,k) for k in it)
    return lines,tuple(D.values()),orbits

def bits(s):
    while s:
        i=s&-s; yield i.bit_length()-1; s-=i

def color(F,U,p):
    vs={}
    for L in F:
        if L>>p&1:
            v=len(vs)+1
            vs.update((i,v) for i in bits(L^(1<<p)))
    assert set(vs)==set(bits(U^(1<<p)))
    with Solver(name='g3') as S:
        S.add_clause([vs[min(vs)]])
        for L in F:
            if L>>p&1 or L.bit_count()!=2: continue
            q=[vs[i] for i in bits(L)]
            S.add_clause(q); S.add_clause([-i for i in q])
        if not S.solve(): return 'ordinary-UNSAT',None
        for L in F:
            if L>>p&1 or L.bit_count()==2: continue
            q=[vs[i] for i in bits(L)]
            assert len(q)==len(set(q))
            S.add_clause(q); S.add_clause([-i for i in q])
            for w in combinations(q,4):
                for pair in combinations(w,2):
                    S.add_clause([-i if i in pair else i for i in w])
        if not S.solve(): return 'full-UNSAT',None
        model=set(S.get_model())
        R=sum(1<<i for i,v in vs.items() if v in model)
        B=U^R^(1<<p)
        for L in F:
            t=[(L&s).bit_count() for s in (1<<p,R,B)]
            assert 1 in t and t.count(0)==1
        return 'nice',(p,list(bits(R)),list(bits(B)))

total=Counter(); profiles=defaultdict(Counter); witnesses=[]; parents={}
for m in (6,8,10,12,5,7,9,14,15,16,18,20,24,11,13,17,21,22,26,28,30):
    lines,D,orbits=make_polygon(m)
    sims=set(); tally=Counter()
    def examine(U):
        if U in sims: return
        sims.add(U); n=U.bit_count()
        F=[L&U for L in D if (L&U).bit_count()>=2]
        h=tuple(sorted(Counter(L.bit_count() for L in F).items()))
        assert sum((3-k)*v for k,v in h)==3
        assert sum(k*(k-1)*v for k,v in h)==n*(n-1)
        w=sum((k-1)*v for k,v in h)
        delta=(n-1)**2-4*(w-n+1)
        mod=any(all(L&M for M in F) for L in F)
        if not mod:
            key=(n,h)
            if key not in parents: parents[key]=(m,[lines[i] for i in bits(U)])
        if n>31: tally['larger parent']+=1; return
        if delta<0 or isqrt(delta)**2!=delta or (n-1-isqrt(delta))%2:
            tally['nonsplit']+=1; return
        a=(n-1-isqrt(delta))//2; b=n-1-a
        if a<7: tally['small root']+=1; return
        if mod: tally['modular']+=1; return
        tally['tested nonmodular']+=1
        C=Counter()
        for p in bits(U):
            res,cert=color(F,U,p); C[res]+=1
            if cert:
                assert sorted(map(len,cert[1:]))==[a,b]
                witnesses.append((m,[lines[i] for i in bits(U)],cert))
        profiles[n,a,b,h][tuple(sorted(C.items()))]+=1
    # Search all unions of the selected dihedral subgroup's orbits, including
    # half-turn-step and third-turn-step subgroups, not just full symmetry.
    for step in (1,2,3):
        if m%step: continue
        for offset in range(2 if step==2 else 1):
            os=orbits(step,offset)
            masks=[sum(1<<i for i in o) for o in os]
            groups=Counter(tuple((L&s).bit_count() for s in masks) for L in D)
            mat=np.array(list(groups),dtype=np.int16).T.copy()
            wt=np.array(list(groups.values()),dtype=np.int32)
            score=np.array([0,0]+[3-i for i in range(2,len(lines)+1)],dtype=np.int16)
            size=list(map(len,os)); rem=[sum(size[i:]) for i in range(len(os)+1)]
            def scan(i,n,U,v):
                if n+rem[i]<20: return
                if i==len(os):
                    if int(score[v]@wt)==3: examine(U)
                    return
                scan(i+1,n,U,v)
                if n+size[i]<=37: scan(i+1,n+size[i],U|masks[i],v+mat[i])
            scan(0,0,0,np.zeros(len(wt),dtype=np.int16))
    total.update(tally)
    print("polygon",m,"distinct simplicial supports by sieve:",dict(tally),flush=True)
print("totals",dict(total))
for k,v in sorted(profiles.items()): print("nonmodular profile and singleton results:",k,dict(v))
for k,(m,A) in sorted(parents.items()):
    print("nonmodular parent representative:",k,"polygon",m,"line labels",A)
print("nice nonmodular singleton witnesses:",len(witnesses))
for w in witnesses[:3]: print("NICE:",w)
```
