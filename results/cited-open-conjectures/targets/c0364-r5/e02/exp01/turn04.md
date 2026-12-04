```python
from fractions import Fraction as Q
from functools import reduce, lru_cache
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random
from time import monotonic
import sympy as sp

clock=monotonic
end=clock()+274
class Budget(Exception): pass

def shape(R,O):
    L=[0]*len(R)
    for r in reversed(range(len(O))): L[r]=L[r+1]+R[r+1]-O[r]
    return tuple(L),tuple(a+b for a,b in zip(L,R))

def setup(R,O,k):
    L,N=shape(R,O)
    n=len(R)
    cells=[[(1+sum(L[s]<c<=N[s] for s in range(r)),
             k-sum(L[s]<c<=N[s] for s in range(r+1,n)))
            for c in range(L[r]+1,N[r]+1)] for r in range(n)]
    # For a row's prefix of letters <=j, enforce the cellwise bounds
    # coming from the entire column, including the as-yet-unfilled rows.
    pref=[[(sum(b<=j for a,b in row),sum(a<=j for a,b in row))
           for j in range(1,k+1)] for row in cells]
    tail=[]
    for r in range(n+1):
        cs=[(col,a,b) for s in range(r,n)
            for col,(a,b) in enumerate(cells[s],L[s]+1)]
        tail.append(tuple(sum(any(c==col and a<=j<=b for c,a,b in cs)
                              for col in {c for c,a,b in cs}) for j in range(1,k+1)))
    return L,N,pref,tail

def tabs(R,O,mu,p=1,cap=4):
    k=len(mu); n=len(R); L,N,pref,tail=setup_cached(R,O,k)
    @lru_cache(None)
    def visit(r,prev,rem):
        if r==n: return [()] if not any(rem) else []
        if any(a>p*b for a,b in zip(rem,tail[r])): return []
        used=tuple(a-b for a,b in zip(mu,rem))
        mx=[min(rem[j],p*R[r],used[j-1]-used[j] if j else p*R[r])
            if j<=r else 0 for j in range(k)]
        mn=[max(0,rem[j]-p*tail[r+1][j]) for j in range(k)]
        if any(a>b for a,b in zip(mn,mx)): return []
        out=[]
        def rec(j,have,cur):
            if j==k:
                if have==p*R[r]:
                    for aft in visit(r+1,cur,tuple(a-b for a,b in zip(rem,cur))):
                        out.append(cur+aft)
                        if cap and len(out)>=cap: break
                return
            lo,hi=pref[r][j]
            upper=p*hi
            if r: upper=min(upper,p*(L[r-1]-L[r])+sum(prev[:j]))
            for z in range(max(mn[j],p*lo-have,p*R[r]-have-sum(mx[j+1:])),
                           min(mx[j],upper-have,p*R[r]-have-sum(mn[j+1:]))+1):
                rec(j+1,have+z,cur+(z,))
                if cap and len(out)>=cap: break
        rec(0,0,())
        return out
    return visit(0,(0,)*k,tuple(mu))

setup_cached=lru_cache(None)(setup)

def primitive(v):
    g=reduce(gcd,v)
    return tuple(x//g for x in v)

def cut(P,vals,bit,deadline,eq=False):
    if clock()>deadline: raise Budget("pencil time")
    pos=[i for i,s in enumerate(vals) if s>0]
    neg=[i for i,s in enumerate(vals) if s<0]
    out=[(v,a|bit) for (v,a),s in zip(P,vals) if s==0]
    if not eq: out.extend(P[i] for i in pos)
    if not pos or not neg: return out
    if len(pos)*len(neg)>1600000: raise Budget(("cross pairs",len(pos),len(neg)))
    common=reduce(int.__and__,(a for _,a in P))
    inc={}
    for i,(_,a) in enumerate(P):
        a^=common
        while a:
            f=a&-a
            inc[f]=inc.get(f,0)|(1<<i)
            a^=f
    allv=(1<<len(P))-1
    for i in pos:
        u,ai=P[i]
        for j in neg:
            v,aj=P[j]
            tight=ai&aj
            s=tight^common
            face=allv
            while s and face.bit_count()>2:
                f=s&-s
                face &= inc[f]
                s ^= f
            if face.bit_count()==2:
                out.append((primitive(tuple(-vals[j]*x+vals[i]*y for x,y in zip(u,v))),
                            tight|bit))
    return out

def pencil(R,O,mu,i,j,deadline):
    # v=(den, den*t, den*row multiplicities); content = mu+t*(e_i-e_j).
    k=len(mu); n=len(R)
    L,N,pref,tail=setup_cached(R,O,k)
    slope=tuple(int(a==i)-int(a==j) for a in range(k))
    # Restrict to a width-six window; inside it use the true chamber walls.
    lo,hi=Q(-3),Q(3)
    for a,b in [(mu[h]-mu[h+1],slope[h]-slope[h+1]) for h in range(k-1)]+[(mu[-1],slope[-1])]:
        if b>0: lo=max(lo,Q(-a,b))
        if b<0: hi=min(hi,Q(-a,b))
    if lo==hi: raise Budget("point interval")
    P=[((lo.denominator,lo.numerator),1),((hi.denominator,hi.numerator),2)]
    nf=2
    for r in range(n):
        off=2+k*r
        if r+1<n:
            m=min(r+1,k)
            P=[(v+tuple(v[0]*R[r] if h==z else 0 for h in range(k)),
                a|((((1<<m)-1)^(1<<z))<<nf)) for v,a in P for z in range(m)]
            nf+=m
        else:
            P=[(v+tuple(mu[h]*v[0]+slope[h]*v[1]-sum(v[2+h::k])
                        for h in range(k)),a) for v,a in P]
        def impose(fn):
            nonlocal nf,P
            P=cut(P,[fn(v) for v,_ in P],1<<nf,deadline)
            nf+=1
        for h in range(k):
            if r==n-1:
                impose(lambda v:v[off+h])
            if r:
                impose(lambda v:(L[r-1]-L[r])*v[0]+sum(v[off-k:off-k+h])-sum(v[off:off+h+1]))
            if r and h:
                impose(lambda v:sum(v[2+h-1:off:k])-sum(v[2+h::k]))
            a,b=pref[r][h]
            if a: impose(lambda v:sum(v[off:off+h+1])-a*v[0])
            if b<R[r]: impose(lambda v:b*v[0]-sum(v[off:off+h+1]))
            if r+1<n:
                def rem(v): return mu[h]*v[0]+slope[h]*v[1]-sum(v[2+h::k])
                impose(rem)
                impose(lambda v:tail[r+1][h]*v[0]-rem(v))
        if len(P)>1600: raise Budget(("partial vertices",r,len(P)))
    return P

def hb(l,u):
    H=[]
    for p in range(1,l.denominator+u.denominator+1):
        for q in range(-((-p*l.numerator)//l.denominator),(p*u.numerator)//u.denominator+1):
            if not any((p-a)*l<=q-b<=(p-a)*u for a,b in H):
                H.append((p,q))
    return H

def geometry(T,p,t):
    v0=T[0][0]
    piv=sp.Matrix([[v0[0]*b-v[0]*a for a,b in zip(v0[2:],v[2:])] for v,_ in T]).rref()[1]
    d=len(piv)
    if d!=2: return d,None
    i,j=piv
    pts=sorted(set((Q(p*v[2+i],v[0]),Q(p*v[2+j],v[0])) for v,_ in T))
    def det(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    def side(seq):
        st=[]
        for z in seq:
            while len(st)>=2 and det(st[-2],st[-1],z)<=0: st.pop()
            st.append(z)
        return st[:-1]
    poly=side(pts)+side(reversed(pts))
    return d,sum(all(det(a,b,(w[i],w[j]))>0 for a,b in zip(poly,poly[1:]+poly[:1])) for w in t)

def line(t):
    a,b,c=sorted(t)
    return all(x+z==2*y for x,y,z in zip(a,b,c))

rng=Random(267001)
rank_hits={}; scan=Counter()
search_end=clock()+32
while clock()<search_end and min((len(v) for v in rank_hits.values()),default=0)<12 or (clock()<search_end and len(rank_hits)<8):
    n=rng.choice((6,7)); k=rng.choice((4,5))
    R=tuple(rng.randint(1,6) for _ in range(n))
    if max(R)<4: continue
    O=tuple(rng.randint(0,min(a,b)) for a,b in zip(R,R[1:]))
    if reduce(gcd,sum(shape(R,O),()))!=1: continue
    cuts=sorted(rng.sample(range(1,sum(R)),k-1))
    mu=tuple(sorted((b-a for a,b in zip([0]+cuts,cuts+[sum(R)])),reverse=True))
    t=tabs(R,O,mu)
    scan[n,k]+=1
    if len(t)==3:
        key=n,k,line(t)
        A=rank_hits.setdefault(key,[])
        if len(A)<30: A.append((R,O,mu))
print("discovery scans",dict(scan),"seed counts by (rank,letters,collinear)",{q:len(v) for q,v in rank_hits.items()},flush=True)

work=[]
for depth in range(30):
    for key in sorted(rank_hits,key=lambda z:(not z[2],-z[1],-z[0])):
        if depth<len(rank_hits[key]): work.append((key,rank_hits[key][depth]))
hist=Counter(); counts=Counter(); mixed=0; examples=set()
for key,(R,O,mu) in work:
    if clock()+4>end: break
    n,k,col=key
    pairs=list(combinations(range(k),2)); rng.shuffle(pairs)
    for i,j in pairs[:2]:
        if clock()+4>end: break
        deadline=min(end,clock()+6.5)
        try:
            P=pencil(R,O,mu,i,j,deadline)
            walls=sorted(set(Q(v[1],v[0]) for v,_ in P))
            assert walls and walls[0]<=0<=walls[-1]
            intervals=list(zip(walls,walls[1:])) or [(walls[0],walls[0])]
            Hs=[hb(l,u) for l,u in intervals]
            H=set().union(*Hs); types={}
            for p,q in sorted(H):
                content=tuple(p*a+q*((h==i)-(h==j)) for h,a in enumerate(mu))
                T=cut(P,[p*v[1]-q*v[0] for v,_ in P],0,deadline,True)
                assert T
                frac=any(any((p*x)%v[0] for x in v[2:]) for v,_ in T)
                t=tabs(R,O,content,p)
                assert t
                dI=geometry(T,p,t) if len(t)==3 else None
                if dI and dI not in ((1,None),(2,0)):
                    for M in range(2,2*max(2,dI[0])+2):
                        f=len(tabs(R,O,tuple(M*x for x in content),M*p,0))
                        if f not in (2*M+1,(M+1)*(M+2)//2):
                            L,N=shape(R,O)
                            print("COUNTEREXAMPLE",tuple(p*a for a in L),content,
                                  tuple(p*a for a in N),"unit tableaux",t,"dimension/interior",dI,
                                  "M,F",M,f,flush=True)
                            raise SystemExit
                    raise AssertionError(("exceptional",R,O,content,dI))
                types[p,q]=(len(t),frac,dI)
            counts["complete pencils"]+=1; counts["closed chambers"]+=len(Hs)
            counts["nonunimodular intervals"]+=sum(len(s)>2 for s in Hs)
            for ty in types.values(): hist[n,k,ty]+=1
            for (l,u),s in zip(intervals,Hs):
                if not any(types[g][1] for g in s): continue
                counts["fractional chambers"]+=1
                qual=[g for g in s if types[g][0]==3]
                if not qual: continue
                mixed+=1
                tag=(n,k,types[qual[0]][2])
                if tag not in examples:
                    examples.add(tag)
                    print("MIXED",R,O,mu,"vary zero-based",i,j,"interval",l,u,
                          "Hilbert generators",[(g,types[g]) for g in s],flush=True)
            for g,ty in types.items():
                if ty[2]==(1,None) and ("seg",n,k) not in examples:
                    examples.add(("seg",n,k))
                    print("SEGMENT",R,O,mu,"vary",i,j,"generator",g,"walls",walls,flush=True)
        except Budget as e:
            counts["skipped pencils"]+=1
print("completed-only statistics",dict(counts),"mixed chambers",mixed,
      "generator histogram, distinct within each pencil",dict(hist),flush=True)
```
