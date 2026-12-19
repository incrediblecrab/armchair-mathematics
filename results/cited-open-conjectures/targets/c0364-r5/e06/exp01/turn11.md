```python
from itertools import combinations, permutations, product
from functools import cache
from collections import Counter
from math import gcd, prod
import time
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

start=time.monotonic()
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
                        if lr(p,q,t,2)==1:H.append(coeff(I)+coeff(J)+coeff(tuple(7-k for k in K)))
H=np.array(H,dtype=np.int64)
assert len(H)==8499
def positions(w):return [j for j in range(21) if w[j//7]>>(j%7)&1]
def rev(w):return int(f"{w:07b}"[::-1],2)
def orbit(w):return {p for t in (w,tuple(map(rev,w))) for p in permutations(t)}
def primitive(a):
    g=gcd(*a)
    return tuple(x//g for x in a) if g else tuple(a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def penalty(w):
    s=[0]+[j+1 for j in range(7) if w>>j&1]+[8]
    return sum((b-a)*(b-a-1)//2 for a,b in zip(s,s[1:]))
ep=[penalty(w) for w in range(128)]
reps=set()
for a in range(128):
    for b in range(a,128):
        for c in range(b,128):
            w=(a,b,c)
            if sum(z.bit_count() for z in w)<=8 and sum(ep[z] for z in w)<=18:reps.add(min(orbit(w)))
reps=sorted(reps,key=lambda w:(len(positions(w)),w))
print("candidate support orbits by number of positive gaps",dict(Counter(len(positions(w)) for w in reps)),flush=True)
class Budget(Exception):pass
def check():
    if time.monotonic()>deadline:raise Budget
def chamber(w):
    J=positions(w);k=len(J)
    unit=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    normals={primitive(row) for row in H[:,J].tolist()}
    if (0,)*k in normals:return None
    F=unit[:]; rays=unit[:]; tight=[((1<<k)-1)^(1<<i) for i in range(k)]
    for h in sorted(normals,key=lambda h:(sum(abs(x) for x in h),h)):
        check()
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
                nxt.append(primitive([sl[i]*b-sl[j]*a for a,b in zip(rays[i],rays[j])]))
                nt.append(e|f)
        assert len(set(nxt))==len(nxt)
        rays,tight=nxt,nt;F.append(h)
    faces={sum(1<<j for j,t in enumerate(tight) if t>>i&1):h for i,h in enumerate(F)}
    facets={u:h for u,h in faces.items() if not any(u!=v and u&v==u for v in faces)}
    return rays,facets

def indices(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b
def partition_triple(w,v):
    gap=[0]*21
    for j,z in zip(positions(w),v):gap[j]=int(z)
    p=[tuple(sum(gap[7*s+i:7*s+7]) for i in range(8)) for s in range(3)]
    const,rem=divmod(sum(map(sum,p)),8)
    assert rem==0
    return (p[0],p[1],tuple(const-x for x in p[2][::-1]))
def lattice(weight):
    k=len(weight);E=sp.eye(k);u=weight[:]
    for j in range(1,k):
        a,b=u[0],u[j]
        s,t,d=map(int,sp.gcdex(a,b))
        assert s*a+t*b==d and d>0
        x,y=E[:,0],E[:,j]
        E[:,0]=s*x+t*y; E[:,j]=-(b//d)*x+(a//d)*y
        u[0]=d;u[j]=0
    E[:,0]*=8//gcd(8,u[0])
    assert abs(E.det())==8//gcd(8,*weight)
    return E
def integral_matrix(A):
    assert all(x.q==1 for x in A)
    return sp.Matrix(A.rows,A.cols,[int(x) for x in A])
class Found(Exception):pass
def verify_count(b):
    c=lr(*b,4)
    if c<4:
        print("UNCOVERED minimal strict triple",b,"exhaustive F(1)",c,flush=True)
        for M in range(2,13):
            val=lr(*(tuple(M*x for x in p) for p in b))
            print("F",M,val,flush=True)
            if c==3 and val not in (2*M+1,(M+1)*(M+2)//2):raise Found
        raise RuntimeError("retained low-count boundary")
def cover(w,rays,facets):
    J=positions(w);k=len(J);weight=[1+j%7 for j in J]
    E=lattice(weight);Einv=E.inv()
    F=list(facets.values())
    A=sp.Matrix(F)*E
    A=sp.Matrix([primitive([int(x) for x in A.row(i)]) for i in range(A.rows)])
    # In lattice coordinates these facet slacks are integral. A witness
    # having only 0/1 slacks is dominated by EVERY strict lattice boundary.
    pivot=A.T.rref()[1]
    assert len(pivot)==k
    B=A[list(pivot),:].inv()
    Y=sp.Matrix(list(product((0,1),repeat=k))).T
    Q=B*Y
    binary=[]
    for j in range(Q.cols):
        z=Q[:,j]
        if any(x.q!=1 for x in z):continue
        vals=A*z
        if min(vals)<0 or max(vals)>1:continue
        v=tuple(map(int,E*z));assert min(v)>=0
        b=partition_triple(w,v)
        assert min(b[2])>=0
        binary.append((sum(b[2]),b,v))
    universal=None
    for _,b,v in sorted(binary):
        if lr(*b,4)==4:
            universal=(v,b)
            break
    if universal is not None and k>7:
        return "universal",{"g":universal[0],"b":universal[1]}
    rr=[tuple(8//gcd(8,dot(weight,v))*x for x in v) for v in rays]
    @cache
    def triang(face,dim):
        if face.bit_count()==dim:return (tuple(indices(face)),)
        check()
        subs={face&t for t in facets if face&t!=face}
        subs=[u for u in subs if not any(u!=v and u&v==u for v in subs)]
        a=max(indices(face),key=lambda j:sum(u>>j&1 for u in subs))
        return tuple((a,)+q for u in subs if not (u>>a&1) for q in triang(u,dim-1))
    cells=triang((1<<len(rr))-1,k)
    h=sp.Matrix([sum(z[i] for z in rr) for i in range(k)])
    vol=0;points=set()
    for simplex in cells:
        check()
        X=sp.Matrix([rr[i] for i in simplex]).T
        Z=integral_matrix(Einv*X)
        det=abs(int(Z.det()));assert det
        vol+=det
        if vol>300000:raise Budget
        invx=X.inv()
        signs=[]
        for i,s in enumerate(invx*h):
            if not s:s=next(z for z in invx.row(i) if z)
            signs.append(bool(s>0))
        if det==1:
            v=tuple(sum(int(X[i,j]) for j in range(k) if signs[j]) for i in range(k))
            assert all(dot(f,v)>0 for f in F)
            points.add(v)
            continue
        adj=integral_matrix(det*Z.inv()).tolist()
        adj=[tuple(map(int,row)) for row in adj]
        U=hermite_normal_form(Z)
        ds=[int(U[i,i]) for i in range(k)]
        assert prod(ds)==det
        xrows=[tuple(map(int,row)) for row in X.tolist()]
        for n,y in enumerate(product(*(range(d) for d in ds))):
            if not n%1024:check()
            p=[dot(row,y)%det for row in adj]
            for i,op in enumerate(signs):
                if not p[i] and op:p[i]=det
            v=tuple(dot(row,p) for row in xrows)
            assert all(x%det==0 for x in v)
            v=tuple(x//det for x in v)
            assert dot(v,weight)%8==0 and all(dot(f,v)>0 for f in F)
            points.add(v)
    slacks=[];minimal=[]
    for v in sorted(points,key=lambda x:(sum(x),x)):
        sl=tuple(dot(f,v) for f in F)
        if any(all(a<=b for a,b in zip(t,sl)) for t in slacks):continue
        minimal.append(v);slacks.append(sl)
    for v in minimal:verify_count(partition_triple(w,v))
    b=partition_triple(w,minimal[0])
    info={"simplices":len(cells),"lattice_volume_sum":vol,"strict_reps":len(points),
          "minimal":len(minimal),"first_gaps":minimal[0],"first_triple":b}
    if k==7:
        info["first_unit_count_exact"]=lr(*b)
        info["universal"]=universal
    return "semigroup cover",info
counts=Counter(); orbits=Counter(); examples={}; done=0
try:
    for w in reps:
        if time.monotonic()-start>215:break
        k=len(positions(w));deadline=min(start+225,time.monotonic()+(35 if k<=7 else 5))
        try:
            C=chamber(w)
            if C is None:key,info="strict-infeasible",{}
            else:key,info=cover(w,*C)
        except Budget:key,info="budget",{}
        counts[k,key]+=len(orbit(w));orbits[k,key]+=1;done+=1
        if k<=7 or (k,key) not in examples:
            print("support",w,"orbit",len(orbit(w)),key,info,flush=True)
            examples[k,key]=w
except Found:
    print("Counterexample certified above",flush=True)
print("completed prefix",done,"of",len(reps),"support orbits; outcomes by ordered supports",dict(counts),
      "by orbit",dict(orbits),"elapsed",round(time.monotonic()-start,1),flush=True)
```
