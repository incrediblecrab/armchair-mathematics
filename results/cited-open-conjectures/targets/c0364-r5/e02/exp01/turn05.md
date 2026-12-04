```python
from fractions import Fraction as Q
from functools import reduce, lru_cache
from collections import Counter, deque
from math import gcd, lcm
from random import Random
from time import monotonic
import sympy as sp

# Vary an actual skew-shape overlap as well as a content transfer.
# b=(p,q,t): row sizes p*R, content p*mu+q*(e_i-e_j), overlap t
# at index s. The seed overlap is the upper edge of the test rectangle.
class Limit(Exception): pass
class Nongeneric(Exception): pass

def prim(v):
    g=reduce(gcd,v)
    return tuple(x//g for x in v) if g else tuple(v)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def cyc(v):
    return zip(v,v[1:]+v[:1])

def hull(ps):
    ps=sorted(set(ps),key=lambda v:(Q(v[1],v[0]),Q(v[2],v[0])))
    if len(ps)<=2: return tuple(ps)
    def half(seq):
        st=[]
        for z in seq:
            while len(st)>=2 and dot(cross(st[-2],st[-1]),z)<=0: st.pop()
            st.append(z)
        return st[:-1]
    return tuple(half(ps)+half(reversed(ps)))

def clip(poly,w):
    if not poly: return ()
    s=[dot(w,z) for z in poly]
    if min(s)>=0: return poly
    if max(s)<=0: return ()
    out=[]
    for (a,b),(x,y) in zip(cyc(poly),cyc(s)):
        if x>=0: out.append(a)
        if x*y<0: out.append(prim(tuple(abs(y)*u+abs(x)*v for u,v in zip(a,b))))
    return hull(out)

def area(poly):
    return sum(Q(a[1]*b[2]-a[2]*b[1],a[0]*b[0]) for a,b in cyc(poly))

def hb(C):
    planes=[cross(a,b) for a,b in cyc(C)]
    j=C.index(min(C)); C=C[j:]+C[:j]
    cand=set(C)
    for a,b in zip(C[1:-1],C[2:]):
        U=(C[0],a,b)
        adj=tuple(cross(U[(i+1)%3],U[(i+2)%3]) for i in range(3))
        D=dot(adj[0],U[0])
        assert D>0
        if D>50000: raise Limit(("boundary determinant",D))
        z=(0,0,0); todo=deque([z]); seen={z}
        moves=tuple(zip(*adj))
        while todo:
            u=todo.popleft()
            if u!=z:
                w=tuple(dot(u,c) for c in zip(*U))
                assert all(x%D==0 for x in w)
                cand.add(tuple(x//D for x in w))
            for move in moves:
                v=tuple((a+b)%D for a,b in zip(u,move))
                if v not in seen:
                    todo.append(v); seen.add(v)
        assert len(seen)==D
    H=[]; slack=[]
    for g in sorted(cand):
        s=tuple(dot(w,g) for w in planes)
        assert min(s)>=0
        if not any(all(a>=b for a,b in zip(s,t)) for t in slack):
            H.append(g); slack.append(s)
    return H

def cut(P,vals,bit,deadline):
    if monotonic()>deadline: raise Limit("vertex computation time")
    pos=[i for i,s in enumerate(vals) if s>0]
    neg=[i for i,s in enumerate(vals) if s<0]
    out=[(v,a|bit) for (v,a),s in zip(P,vals) if s==0]
    out.extend(P[i] for i in pos)
    if not pos or not neg: return out
    if len(pos)*len(neg)>1600000: raise Limit(("vertex pairs",len(pos),len(neg)))
    common=reduce(int.__and__,(a for _,a in P))
    incidence={}
    for i,(_,a) in enumerate(P):
        a^=common
        while a:
            f=a&-a
            incidence[f]=incidence.get(f,0)|(1<<i)
            a^=f
    allv=(1<<len(P))-1
    for i in pos:
        u,ai=P[i]
        for j in neg:
            v,aj=P[j]; tight=ai&aj
            s=tight^common; face=allv
            while s and face.bit_count()>2:
                f=s&-s; face&=incidence[f]; s^=f
            if face.bit_count()==2:
                out.append((prim(tuple(-vals[j]*x+vals[i]*y for x,y in zip(u,v))),tight|bit))
    return out

def family(R,O,mu,i,j,s):
    n,k=len(R),len(mu)
    free=[(r,h) for r in range(n-1) for h in range(1,min(k,r+1))]
    d=len(free); m=3+d
    def unit(a): return tuple(int(h==a) for h in range(m))
    def add(*vs): return tuple(map(sum,zip(*vs))) if vs else (0,)*m
    def mul(c,v): return tuple(c*x for x in v)
    def sub(v,w): return add(v,mul(-1,w))
    p,q,t=map(unit,range(3)); zero=mul(0,p)
    rows=[mul(a,p) for a in R]
    content=[add(mul(a,p),mul(int(h==i)-int(h==j),q)) for h,a in enumerate(mu)]
    gaps=[sub(rows[r+1],t if r==s else mul(O[r],p)) for r in range(n-1)]
    L=[add(*gaps[r:]) for r in range(n)]
    N=[add(l,a) for l,a in zip(L,rows)]
    X=[[zero]*k for _ in R]
    for h,(r,z) in enumerate(free): X[r][z]=unit(3+h)
    for r in range(n-1): X[r][0]=sub(rows[r],add(*X[r][1:]))
    for h in range(k): X[-1][h]=sub(content[h],add(*(row[h] for row in X[:-1])))
    cons=[]
    for r,row in enumerate(X):
        cons+=row
        for h in range(k):
            if r: cons.append(sub(add(gaps[r-1],*X[r-1][:h]),add(*row[:h+1])))
            if h:
                cons.append(sub(add(*(a[h-1] for a in X[:r])),
                                add(*(a[h] for a in X[:r+1]))))
    cons=sorted(set(prim(v) for v in cons if any(v)))
    return free,cons,[x for row in X for x in row],L,N,content

def vertices(L,N,mu,deadline):
    n,k=len(L),len(mu); R=[b-a for a,b in zip(L,N)]
    def union_size(ints):
        top=0; ans=0
        for a,b in sorted(ints):
            if b>max(top,a): ans+=b-max(top,a)
            top=max(top,b)
        return ans
    tail=[]
    for r in range(n+1):
        bounds=[]
        for h in range(1,k+1):
            ints=[]
            for a in range(max(r,h-1),n):
                left=max(L[a],N[a+k-h+1] if a+k-h+1<n else 0)
                right=min(N[a],L[a-h] if a>=h else N[a])
                if left<right: ints.append((left,right))
            bounds.append(union_size(ints))
        tail.append(bounds)
    P=[((1,),0)]; nf=0
    for r in range(n):
        off=1+k*r
        if r==n-1:
            P=[(v+tuple(mu[h]*v[0]-sum(v[1+h::k]) for h in range(k)),a) for v,a in P]
        else:
            m=min(r+1,k)
            P=[(v+tuple(R[r]*v[0] if h==z else 0 for h in range(k)),
                a|((((1<<m)-1)^(1<<z))<<nf)) for v,a in P for z in range(m)]
            nf+=m
        def put(fn):
            nonlocal nf,P
            P=cut(P,[fn(v) for v,_ in P],1<<nf,deadline); nf+=1
        for h in range(k):
            if r==n-1: put(lambda v:v[off+h])
            if r: put(lambda v:(L[r-1]-L[r])*v[0]+sum(v[off-k:off-k+h])-sum(v[off:off+h+1]))
            if r and h: put(lambda v:sum(v[h:off:k])-sum(v[1+h::k]))
            a=max(0,N[r+k-h-1]-L[r]) if r+k-h-1<n else 0
            b=R[r]-(max(0,N[r]-L[r-h-1]) if r>=h+1 else 0)
            if a: put(lambda v:sum(v[off:off+h+1])-a*v[0])
            if b<R[r]: put(lambda v:b*v[0]-sum(v[off:off+h+1]))
            if r<n-1:
                def rem(v): return mu[h]*v[0]-sum(v[1+h::k])
                put(rem)
                put(lambda v:tail[r+1][h]*v[0]-rem(v))
        if len(P)>2200: raise Limit(("row vertices",r,len(P)))
    return [v for v,_ in P]

def lift(rows,d):
    # Solve all tight constraints, not only one invertible subsystem.
    # An additional equation on b alone signals an accidental chamber wall.
    piv={}
    for row in rows:
        a=row[3:]+tuple(-x for x in row[:3])
        while True:
            i=next((i for i in range(d) if a[i]),None)
            if i is None:
                if any(a[d:]): raise Nongeneric
                break
            if i not in piv: piv[i]=a; break
            z=piv[i]
            a=prim(tuple(z[i]*x-a[i]*y for x,y in zip(a,z)))
    assert len(piv)==d
    y=[None]*d
    for i in reversed(range(d)):
        a=piv[i]
        y[i]=tuple((a[d+j]-sum(a[h]*y[h][j] for h in range(i+1,d)))/Q(a[i]) for j in range(3))
    D=lcm(*(x.denominator for row in y for x in row))
    return D,[tuple(int(D*x) for x in row) for row in y]

def subst(z,D,U):
    v=[D*x for x in z[:3]]
    for a,u in zip(z[3:],U):
        if a:
            for j in range(3): v[j]+=a*u[j]
    return tuple(v)

def count(L,N,mu,T,cap):
    n,k=len(L),len(mu)
    lo=[min(-((-v[a])//v[0]) for v in T) for a in range(1,1+n*k)]
    hi=[max(v[a]//v[0] for v in T) for a in range(1,1+n*k)]
    @lru_cache(None)
    def visit(r,prev,rem):
        if r==n: return [()] if not any(rem) else []
        used=tuple(a-b for a,b in zip(mu,rem))
        mn=lo[r*k:r*k+k]
        mx=[min(z,rem[h],used[h-1]-used[h] if h else z) for h,z in enumerate(hi[r*k:r*k+k])]
        R=N[r]-L[r]; out=[]
        def rec(h,have,row):
            if h==k:
                if have==R:
                    for tail in visit(r+1,row,tuple(x-y for x,y in zip(rem,row))):
                        out.append(row+tail)
                        if cap and len(out)>=cap: break
                return
            u=min(mx[h],R-have-sum(mn[h+1:]))
            if r: u=min(u,L[r-1]-L[r]+sum(prev[:h])-have)
            for x in range(max(mn[h],R-have-sum(mx[h+1:])),u+1):
                rec(h+1,have+x,row+(x,))
                if cap and len(out)>=cap: break
        rec(0,0,())
        return out
    return visit(0,(0,)*k,tuple(mu))

def geom(T,tabs):
    z=T[0]
    piv=sp.Matrix([[z[0]*b-v[0]*a for a,b in zip(z[1:],v[1:])] for v in T]).rref()[1]
    d=len(piv)
    if d!=2: return d,None
    i,j=piv
    H=hull(prim((v[0],v[1+i],v[1+j])) for v in T)
    I=sum(all(dot(cross(u,v),(1,w[i],w[j]))>0 for u,v in cyc(H)) for w in tabs)
    return d,I

def outside(poly,W):
    inside=poly
    for w in W: inside=clip(inside,w)
    if not inside: return [poly]
    pieces=[]; cur=poly
    for w in W:
        piece=clip(cur,tuple(-a for a in w))
        if piece: pieces.append(piece)
        cur=clip(cur,w)
    assert area(poly)==area(inside)+sum(map(area,pieces))
    return pieces

def run(R,O,mu,i,j,s,ql,qr,tl,tr,seconds):
    deadline=monotonic()+seconds
    n,k=len(R),len(mu)
    assert reduce(gcd,R)==1 and i!=j
    # In the span, integral partitions force p integral by row sizes;
    # then q by content, and t by the varying adjacent partition gap.
    free,cons,X,L,N,B=family(R,O,mu,i,j,s)
    def bd(g): return [tuple(dot(z[:3],g) for z in A) for A in (L,N,B)]
    outer=hull([(1,q,t) for q in (ql,qr) for t in (tl,tr)])
    pending=[outer]; covered=Q(0); rng=Random(72)
    cache={}; types={}; hist=Counter(); mix=0; nc=0; maxp=0; printed=False
    def chamber(g):
        l,v,b=bd(g); P=vertices(l,v,b,deadline)
        assert P,("infeasible sample",g,l,v,b)
        ineq=set(); maps=[]
        for z in P:
            y=[z[1+k*r+h] for r,h in free]
            arg=tuple(z[0]*a for a in g)+tuple(y)
            sl=[dot(c,arg) for c in cons]
            assert min(sl)>=0
            eq=tuple(c for c,a in zip(cons,sl) if not a)
            if eq not in cache:
                D,U=lift(eq,len(free))
                ws=tuple(set(prim(subst(c,D,U)) for c in cons))
                fm=tuple(subst(x,D,U) for x in X)
                cache[eq]=D,fm,ws
            D,fm,ws=cache[eq]
            assert all(dot(x,g)*z[0]==D*a for x,a in zip(fm,z[1:]))
            ineq.update(w for w in ws if any(w)); maps.append((D,fm))
        C=outer
        for w in sorted(ineq):
            if dot(w,g)==0: raise Nongeneric
            assert dot(w,g)>0
            C=clip(C,w)
        return C,maps
    try:
        while pending:
            if monotonic()>deadline: raise Limit("family time")
            K=max(pending,key=area)
            for attempt in range(16):
                weights=[rng.randint(1,131) for v in K]
                g=prim(tuple(dot(weights,col) for col in zip(*K)))
                try:
                    C,maps=chamber(g); break
                except Nongeneric: pass
            else: raise Limit("nongeneric samples")
            assert C and area(C)>0
            W=[cross(a,b) for a,b in cyc(C)]
            H=hb(C)
            def at(u):
                return sorted({prim((D,)+tuple(dot(row,u) for row in fm)) for D,fm in maps})
            for u in H:
                if u in types: continue
                T=at(u); l,v,b=bd(u)
                tabs=count(l,v,b,T,4)
                assert tabs
                frac=any(z[0]!=1 for z in T)
                typ=geom(T,tabs) if len(tabs)==3 else None
                if typ and typ not in ((1,None),(2,0)):
                    for M in range(2,2*max(2,typ[0])+2):
                        gu=tuple(M*a for a in u); l2,v2,b2=bd(gu)
                        f=len(count(l2,v2,b2,at(gu),0))
                        if f not in (2*M+1,(M+1)*(M+2)//2):
                            print("COUNTEREXAMPLE lambda,mu,nu",l,b,v,"three row arrays",tabs,
                                  "dimension/interior",typ,"M,F",M,f,flush=True)
                            raise SystemExit
                    raise AssertionError(("exceptional geometry",u,typ))
                types[u]=(len(tabs),frac,typ); hist[types[u]]+=1
            mixed=any(types[u][0]==3 for u in H) and any(types[u][1] for u in H)
            if mixed and not printed:
                print("MIXED rays",C,"Hilbert basis",[(u,types[u]) for u in H],flush=True)
                for u in (next(u for u in H if types[u][0]==3),next(u for u in H if types[u][1])):
                    l,v,b=bd(u); T=at(u); f=count(l,v,b,T,501)
                    print("  boundary lambda,mu,nu",l,b,v,"tableau count capped at 501",len(f),
                          "unit arrays" if len(f)==3 else "fractional vertex (den,numerators)",
                          f if len(f)==3 else next(z for z in T if z[0]>1),flush=True)
                printed=True
            new=[piece for K0 in pending for piece in outside(K0,W)]
            assert sum(map(area,pending))-sum(map(area,new))==area(C)
            pending=new; covered+=area(C); nc+=1; mix+=int(mixed); maxp=max(maxp,max(u[0] for u in H))
    except Limit as e:
        print("budget",e,flush=True)
    print("COVERAGE",covered/area(outer),"closed cones",nc,"mixed",mix,
          "distinct boundary generators",len(types),"max p",maxp,"histogram",dict(hist),flush=True)

for args in [
    ((5,2,2,6,1,2,4),(1,2,1,1,1,2),(12,6,2,2),0,2,1,-1,0,0,2,46),
    ((5,4,5,3,4,1,6),(2,4,3,2,0,1),(14,8,4,1,1),1,2,1,-1,0,2,4,56),
    ((2,4,4,6,5,1),(1,2,4,1,1),(7,5,4,3,3),3,4,2,0,1,2,4,50),
    ((1,5,1,1,5,2),(0,0,0,0,2),(5,5,4,1),0,2,4,0,2,0,2,46),
    ((5,2,2,6,1,2,4),(1,2,1,1,1,2),(12,6,2,2),0,2,5,-2,0,0,2,54),
]:
    print("FAMILY rows,overlaps,content,i,j,s,q-range,t-range",args[:-1],flush=True)
    run(*args)
```
