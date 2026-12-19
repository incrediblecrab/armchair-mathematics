```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
from math import gcd, prod
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Exhaust *unbounded* gap magnitudes on the sparsest supports with flag
# statistic >=3. Compute a finite set of strict boundaries whose translates
# by the LR semigroup cover the entire strict lattice of each support.
@cache
def lr(p,q,v,cap=None):
    if sum(p)+sum(q)!=sum(v) or any(x>y for x,y in zip(p,v)) or any(x>y for x,y in zip(q,v)):
        return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i],p[i],-1)]
    used=[0]*len(q); val={}; hits=0
    def visit(k):
        nonlocal hits
        if k==len(cells):
            hits+=1
            return
        i,j=cells[k]
        for x in range(val.get((i-1,j),-1)+1,val.get((i,j+1),i)+1):
            if used[x]>=q[x] or (x and used[x]>=used[x-1]):continue
            val[i,j]=x;used[x]+=1
            visit(k+1)
            used[x]-=1;del val[i,j]
            if cap is not None and hits>=cap:return
    visit(0)
    return hits

H=[]
for r in range(1,8):
    by={}
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        by.setdefault(sum(p),[]).append((I,p))
    @cache
    def coeff(I):
        return tuple(8*sum(i<k for i in I)-r*k for k in range(1,8))
    for a,L in by.items():
        for b,Q in by.items():
            for I,p in L:
                for J,q in Q:
                    for K,t in by.get(a+b,()):
                        if lr(p,q,t,2)==1:
                            H.append(coeff(I)+coeff(J)+coeff(tuple(7-k for k in K)))
H=np.array(H,dtype=np.int64)
assert len(H)==8499
def positions(w):return [j for j in range(21) if w[j//7]>>(j%7)&1]
def rev(w):return int(f"{w:07b}"[::-1],2)
def orbit(w):
    return {p for t in (w,tuple(map(rev,w))) for p in permutations(t)}
def primitive(a):
    g=gcd(*a)
    return tuple(x//g for x in a) if g else tuple(a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def penalty(w):
    s=[0]+[j+1 for j in range(7) if w>>j&1]+[8]
    return sum((b-a)*(b-a-1)//2 for a,b in zip(s,s[1:]))
ep=[penalty(w) for w in range(128)]
reps=set();nordered=0
for a in range(128):
    for b in range(a,128):
        for c in range(b,128):
            w=(a,b,c)
            if sum(z.bit_count() for z in w)>7 or sum(ep[z] for z in w)>18:continue
            reps.add(min(orbit(w)))
print("all <=7-gap statistic>=3 supports:",sorted(reps),
      "ordered",sum(len(orbit(w)) for w in reps),flush=True)

# Exact incremental double description. Two rays are adjacent iff no third
# extreme ray has every supporting equality common to the pair.
def chamber(w):
    J=positions(w);k=len(J)
    unit=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    normals={primitive(tuple(row)) for row in H[:,J].tolist()}
    if (0,)*k in normals:return None
    F=unit[:]; rays=unit[:]; tight=[((1<<k)-1)^(1<<i) for i in range(k)]
    for h in sorted(normals,key=lambda h:(sum(abs(x) for x in h),h)):
        sl=[dot(h,v) for v in rays]
        if max(sl)<=0:return None
        if min(sl)>=0:continue
        pos=[i for i,v in enumerate(sl) if v>0]
        neg=[i for i,v in enumerate(sl) if v<0]
        live=[i for i,v in enumerate(sl) if v>=0]
        nxt=[rays[i] for i in live]
        f=1<<len(F)
        nt=[tight[i]|(f if sl[i]==0 else 0) for i in live]
        for i in pos:
            for j in neg:
                e=tight[i]&tight[j]
                if e.bit_count()<k-2:continue
                if any(z!=i and z!=j and e&t==e for z,t in enumerate(tight)):continue
                nxt.append(primitive(tuple(sl[i]*b-sl[j]*a for a,b in zip(rays[i],rays[j]))))
                nt.append(e|f)
        assert len(set(nxt))==len(nxt)
        rays,tight=nxt,nt;F.append(h)
    assert all(min(dot(h,v) for v in rays)>=0 and max(dot(h,v) for v in rays)>0 for h in normals)
    allr=(1<<len(rays))-1
    faces={sum(1<<j for j,t in enumerate(tight) if t>>i&1):h for i,h in enumerate(F)}
    facets={u:h for u,h in faces.items() if not any(u!=v and u&v==u for v in faces)}
    assert all(sp.Matrix([r for j,r in enumerate(rays) if u>>j&1]).rank()==k-1 for u in facets)
    return rays,facets

def indices(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b

def cover(w,rays,facets):
    J=positions(w);k=len(J)
    weight=[1+j%7 for j in J]
    # Use a basis E of the lattice {x in Z^k : weight*x = 0 mod 8}.
    E=sp.eye(k);u=weight[:]
    for j in range(1,k):
        if not u[j]:continue
        a,b=u[0],u[j]
        s,t,d=map(int,sp.gcdex(a,b))
        assert s*a+t*b==d and d>0
        x,y=E[:,0],E[:,j]
        E[:,0]=s*x+t*y; E[:,j]=-(b//d)*x+(a//d)*y
        u[0]=d;u[j]=0
    E[:,0]*=8//gcd(8,u[0])
    assert abs(E.det())==8//gcd(8,*weight)
    Einv=E.inv()
    rr=[]
    for v in rays:
        mult=8//gcd(8,dot(weight,v))
        rr.append(tuple(mult*x for x in v))
    allr=(1<<len(rr))-1
    @cache
    def triang(face,dim):
        if face.bit_count()==dim:return (tuple(indices(face)),)
        subs={face&t for t in facets if face&t!=face}
        subs=[u for u in subs if not any(u!=v and u&v==u for v in subs)]
        a=max(indices(face),key=lambda j:sum(u>>j&1 for u in subs))
        return tuple((a,)+q for u in subs if not (u>>a&1) for q in triang(u,dim-1))
    simplices=triang(allr,k)
    # A generic interior displacement selects half-open cells: b-epsilon*h
    # falls in exactly one full-dimensional simplex for every strict b.
    h=sp.Matrix([sum(z[i] for z in rr) for i in range(k)])
    cells=[];vol=0
    for simplex in simplices:
        X=sp.Matrix([rr[i] for i in simplex]).T
        Z=Einv*X
        assert all(x.q==1 for x in Z)
        det=abs(int(Z.det()))
        assert det
        vol+=det;cells.append((simplex,det))
    print("support",w,"rays",len(rays),"facets",len(facets),"simplices",len(cells),
          "fundamental points with multiplicity",vol,flush=True)
    if vol>300000:
        print("not exhausted: parallelepiped budget",flush=True)
        return
    allpoints=set()
    for simplex,det in cells:
        X=sp.Matrix([rr[i] for i in simplex]).T
        Z=Einv*X
        adj=det*Z.inv(); invx=X.inv()
        signs=[]
        for i,s in enumerate(invx*h):
            if not s:s=next(z for z in invx.row(i) if z)
            signs.append(s>0)
        U=hermite_normal_form(Z)
        ds=[int(U[i,i]) for i in range(k)]
        assert prod(ds)==det
        adj=[[int(adj[i,j]) for j in range(k)] for i in range(k)]
        xrows=X.tolist()
        xrows=[tuple(map(int,row)) for row in xrows]
        for y in product(*(range(d) for d in ds)):
            p=[dot(row,y)%det for row in adj]
            for i,op in enumerate(signs):
                if not p[i] and op:p[i]=det
            v=tuple(dot(row,p) for row in xrows)
            assert all(x%det==0 for x in v)
            v=tuple(x//det for x in v)
            assert dot(v,weight)%8==0 and all(dot(f,v)>0 for f in facets.values())
            allpoints.add(v)
    # Pareto minima in exact facet slacks suffice. The difference is in the
    # LR cone and satisfies the trace congruence, so saturation translates
    # four distinct hives even when the difference is on a Horn wall.
    minimal=[];slacks=[]
    F=list(facets.values())
    for v in sorted(allpoints,key=lambda v:(sum(v),v)):
        sl=tuple(dot(f,v) for f in F)
        if any(all(a<=b for a,b in zip(t,sl)) for t in slacks):continue
        minimal.append(v);slacks.append(sl)
    cdist=Counter();examples={}
    for v in minimal:
        gaps=[0]*21
        for j,z in zip(J,v):gaps[j]=z
        parts=[tuple(sum(gaps[7*s+i:7*s+7]) for i in range(8)) for s in range(3)]
        const=sum(map(sum,parts))//8
        b=(parts[0],parts[1],tuple(const-x for x in parts[2][::-1]))
        assert min(b[2])>=0 and min(H@np.array(gaps))>0
        c=lr(*b,4);cdist[c]+=1;examples.setdefault(c,b)
        if c<4:
            print("SURVIVOR",w,v,b,c,flush=True)
            if c==3:
                for M in range(2,9):
                    val=lr(*(tuple(M*x for x in p) for p in b))
                    print("dilation",M,val,flush=True)
                    if val not in (2*M+1,(M+1)*(M+2)//2):break
    print("distinct strict representatives",len(allpoints),"minimal",len(minimal),
          "unit counts (4 means >=4)",dict(cdist),"first boundaries",examples,flush=True)
    if 4 in examples:print("first four-plus exact count",lr(*examples[4]),flush=True)
for w in sorted(reps):
    C=chamber(w)
    if C is None:
        print("strict-infeasible",w,flush=True)
    else:
        cover(w,*C)
```
