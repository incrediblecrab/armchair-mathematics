```python
from fractions import Fraction as F
from itertools import combinations, permutations, product
from functools import reduce
from math import gcd, lcm, isqrt, floor, atan2
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Test whether the strict physical margins survive arbitrary refinements
# of ALL the candidate bases at once. For a piecewise constant witness
# on the split body's tetrahedral mesh, a line integral is piecewise
# affine in base coordinates. Use the actual rational line arrangement
# to bound it on every chamber, including the one-sided limits at seams.
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(d):
    g=reduce(gcd,d,0)
    if not g:return None
    if next(x for x in d if x)<0:g=-g
    return tuple(x//g for x in d)
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def norm2(d):return dot(d,d)+sum(d)**2
def mesh(T,n):
    out=[]
    for base in product(range(n),repeat=3):
        for perm in permutations(range(3)):
            q=list(base);W=[]
            for j in (*perm,None):
                a,b,c=q
                if not n>=a>=b>=c>=0:break
                w=(n-a,a-b,b-c,c)
                W.append(tuple(sum(t*v[k] for t,v in zip(w,T)) for k in range(3)))
                if j is not None:q[j]+=1
            if len(W)==4:out.append(W)
    assert len(out)==n**3
    return out
def facets(T):
    P=[]
    for i in range(4):
        a,b,c=[v for j,v in enumerate(T) if j!=i]
        n=cross(sub(b,a),sub(c,a));p=prim(n+(-dot(n,a),))
        P.append(p if dot(p,T[i]+(1,))>0 else tuple(-v for v in p))
    return P
def run(L,p,q,s,n):
    V=[(0,0,0),(L,0,0),(0,L,0),(p,q,L-s),(p,q,-s)]
    tiles=[t for i,j in [(0,1),(1,2),(2,0)] for t in mesh([V[i],V[j],V[3],V[4]],n)]
    V=[tuple(n*z for z in v) for v in V]
    P=[facets(t) for t in tiles]
    vol=[F(abs(dot(sub(b,a),cross(sub(c,a),sub(d,a)))),6) for a,b,c,d in tiles]
    fac=[]
    for a,b,c in combinations(V,3):
        h=cross(sub(b,a),sub(c,a));ss=[dot(h,sub(v,a)) for v in V]
        if min(ss)>=0 or max(ss)<=0:fac.append(h)
    assert len(fac)==6 and sum(vol)==F((n*L)**3,6)
    def br(d):return F(sum(abs(dot(h,d)) for h in fac),2)
    rays={prim(cross(a,b)) for a,b in combinations(fac,2)}-{None}
    m2=min(br(d)**2/norm2(d) for d in rays)
    D=[]
    def add(d):
        d=prim(d)
        if d and d not in D:D.append(d)
    for i,j in [(3,4),(1,2),(0,2),(0,1)]:add(sub(V[i],V[j]))
    for a,b in combinations(V,2):add(sub(a,b))
    nedge=len(D)
    for i,j in combinations(range(5),2):
        for k,r in combinations([a for a in range(5) if a not in (i,j)],2):
            add(tuple(V[i][z]+V[j][z]-V[k][z]-V[r][z] for z in range(3)))
    for d in sorted(rays):add(d)
    nt=len(tiles)
    rows=[];ends=[0];prices=[]
    scale=10**7
    for d in D:
        k=max(range(3),key=lambda j:abs(d[j]))
        if d[k]<0:d=tuple(-x for x in d)
        a,b=[j for j in range(3) if j!=k]
        def chart(v):return (d[k]*v[a]-d[a]*v[k],d[k]*v[b]-d[b]*v[k],1)
        lines=set()
        for T in tiles:
            for x,y in combinations(T,2):
                v=prim(cross(chart(x),chart(y)))
                if v:lines.add(v)
        vs=set()
        for x,y in combinations(lines,2):
            h=cross(x,y)
            if h[2]:
                g=reduce(gcd,h)*(1 if h[2]>0 else -1)
                vs.add(tuple(z//g for z in h))
        slopes=[[dot(h[:3],d) for h in pp] for pp in P]
        bval=br(d)
        factors=[bval/(2*v) for v in vol]
        uniq=set()
        for X,Y,H in vs:
            fixed=[];conditional=[];normals=set()
            for j,(pp,ss) in enumerate(zip(P,slopes)):
                vals=[h[a]*X+h[b]*Y+h[3]*d[k]*H for h in pp]
                if any(z<0 and not m for z,m in zip(vals,ss)):continue
                lo=max(F(-z,m) for z,m in zip(vals,ss) if m>0)
                hi=min(F(-z,m) for z,m in zip(vals,ss) if m<0)
                if hi<=lo:continue
                coef=factors[j]*(hi-lo)/(d[k]*H)
                upper=-(-coef.numerator*scale//coef.denominator)
                boundary=[(h[a],h[b]) for h,z,m in zip(pp,vals,ss) if not z and not m]
                if not boundary:fixed.append((j,upper))
                else:
                    conditional.append((j,upper,boundary))
                    normals.update(prim(v) for v in boundary)
            if not conditional:
                if fixed:uniq.add(tuple(fixed))
                continue
            # Pick an integer test vector in every open sector. The sorting
            # is checked by exact determinants to avoid trusting atan2.
            fan=sorted({w for x,y in normals for w in [(y,-x),(-y,x)]},key=lambda w:atan2(w[1],w[0]))
            for u,v in zip(fan,fan[1:]+fan[:1]):
                assert det(u,v)>=0
                t=(u[0]+v[0],u[1]+v[1]) if det(u,v)>0 else (-u[1],u[0])
                assert det(u,t)>0 and det(t,v)>0
                r=fixed+[(j,z) for j,z,bd in conditional if all(dot(h,t)>0 for h in bd)]
                if r:uniq.add(tuple(sorted(r)))
        rows.extend(sorted(uniq));ends.append(len(rows))
        f=bval*bval/(m2*norm2(d))
        prices.append(F(isqrt(f.numerator*10**20//f.denominator),10**10))
    ix=[];data=[];ptr=[0]
    for row in rows:
        ix.extend(j for j,z in row);data.extend(z for j,z in row);ptr.append(len(ix))
    M=csr_matrix((np.array(data,dtype=np.int64),ix,ptr),shape=(len(rows),nt))
    print("Radon",(L,p,q,s),"mesh",n,"tiles/arrangement rows",nt,len(rows),
          "base-scale min brightness squared",m2/n**4,flush=True)
    for nd in sorted(set([4,nedge,len(D)])):
        T=M[:ends[nd]]
        for name,pr in [("affine-independent",[F(1)]*nd),("regular physical",prices[:nd])]:
            b=np.repeat(np.array(pr,float),np.diff(ends[:nd+1]))
            fit=linprog(-np.ones(nt),A_ub=T/scale,b_ub=b,bounds=(0,None),method="highs")
            assert fit.success
            Q=10**10
            w=[max(0,floor(x*Q)) for x in fit.x]
            # Integer, no machine-overflow-dependent dot products here.
            sc=max([F(Q)]+[F(max((sum(w[j]*z for j,z in row)
                                   for row in rows[ends[i]:ends[i+1]]),default=0),scale)/pr[i]
                              for i in range(nd)])
            lb=F(sum(w))/sc
            print(nd,"arbitrary-base axes",name,"exact lower",lb,float(lb),
                  "mass support",sum(bool(x) for x in w),flush=True)
for args in [(12,1,3,2,2),(8,1,2,3,2),(12,4,4,6,2),(9,1,1,1,2)]:
    run(*args)
```
