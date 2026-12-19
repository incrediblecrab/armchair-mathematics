```python
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm
from time import monotonic
from collections import Counter

import numpy as np
from scipy.optimize import linprog

start = monotonic()
# Mixed cut: u,v are adjacent left terminals, z is the third. Keep the
# exterior law e of their other neighbors x,y and of z. On the independent
# right side use several smaller planar completions. Unlike a fixed mixture,
# choose the mixing coefficients AFTER seeing all the completion laws.
forms = ((-1,1,1,1,2),(3,-1,-1,0,-1),(3,-1,0,-1,-1),(0,1,0,0,0),
         (3,0,-1,-1,-1),(0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1))
pm = (3,5,6)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
def det(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))
def det4(a,b,c,d):
    return sum((-1)**i*a[i]*det(*(r[:i]+r[i+1:] for r in (b,c,d))) for i in range(4))
@lru_cache(None)
def vertices(rows):
    out=set()
    for B in combinations(rows,4):
        cols=list(zip(*(r[1:] for r in B)))
        d=det4(*cols)
        if not d:
            continue
        b=tuple(-r[0] for r in B)
        x=[det4(*(cols[:i]+[b]+cols[i+1:])) for i in range(4)]
        if d<0:
            x=[-s for s in x]
            d=-d
        if all(r[0]*d+dot(r[1:],x)>=0 for r in rows):
            out.add(tuple(F(r[0]*d+dot(r[1:],x),d) for r in forms))
    assert out
    return tuple(sorted(out))
def overlap(j,sign,constant):
    return (constant,*(sign*int(i==j) for i in range(3)),sign)

E=vertices(forms+(overlap(0,-1,2),))
assert len(E)==15
def tree(legs):
    # For paths of lengths 1,2,3 from a terminal to the center, the center
    # respectively avoids it, overlaps it by >=1, or overlaps it by <=2.
    idx=[i for i in range(3) if legs[i] in (2,3)]
    derived=set()
    for lam in product(range(-2,3),repeat=1+len(idx)):
        if any((v<0 if legs[i]==2 else v>0) for i,v in zip(idx,lam[1:])):
            continue
        need=3*lam[0]+sum(v*(1 if legs[i]==2 else 2) for i,v in zip(idx,lam[1:]))
        w=[max(0,lam[0]+sum(v*((m>>i)&1) for i,v in zip(idx,lam[1:])))
           if not any((m>>i&1) and legs[i]==1 for i in range(3)) else 0
           for m in range(8)]
        r=[sum(wi*fm[j] for wi,fm in zip(w,forms)) for j in range(5)]
        r[0]-=need
        if any(r[1:]):
            div=gcd(*r)
            derived.add(tuple(v//div for v in r))
        else:
            assert r[0]>=0
    return sorted(derived,key=lambda r:(sum(abs(v) for v in r[1:]),r))

gad=[("none",0,-1,[])]
for j in range(3):
    for k in (1,2,3):
        row=overlap(j,-1,0) if k==1 else overlap(j,1,-1) if k==2 else overlap(j,-1,2)
        gad.append((f"p{pm[j]}:{k}",k-1,j if k==1 else -1,[row]))
for legs in product(range(1,4),repeat=3):
    gad.append(("t"+"".join(map(str,legs)),sum(legs)-2,-1,tree(legs)))

def region(rows):
    keep=list(forms)
    # Dropping a valid inequality is harmless: every vertex is taken from
    # the exact outer polytope defined by the retained integer inequalities.
    for r in rows:
        A=np.array(keep)
        sol=linprog(r[1:],A_ub=-A[:,1:],b_ub=A[:,0],bounds=(None,None),method="highs-ds")
        assert sol.success
        if sol.fun+r[0]<-1e-8:
            keep.append(r)
    return vertices(tuple(keep))

def integerize(xs):
    vals=[F(float(v)).limit_denominator(10**7) for v in xs]
    d=lcm(*(q.denominator for q in vals))
    return d,np.array([q.numerator*(d//q.denominator) for q in vals],dtype=object)

def mix_test(e,chosen):
    S=[s for s in range(8) if e[s]]
    T=[t for t in range(8) if any(h[t] for h in chosen)]
    cols=[(s,t,k) for s,t,k in product(S,T,(0,1,2)) if not(s&t&4 or k&(s|t))]
    # Equations: exterior law, marginals of u and v, resulting right law,
    # and sum of mixing coefficients. Use all 8 right rows even for zeros,
    # so the same exact separator can be tested on a new law.
    rhs=[e[s] for s in S]+[3,3]+[0]*8+[1]
    a=len(S)+2
    P=[[int(s==r) for s,t,k in cols]+[0]*len(chosen) for r in S]
    P.extend([[int(k==j) for s,t,k in cols]+[0]*len(chosen) for j in (1,2)])
    P.extend([[int(t==j) for s,t,k in cols]+[-h[j] for h in chosen] for j in range(8)])
    P.append([0]*len(cols)+[1]*len(chosen))
    ds=[lcm(*(F(v).denominator for v in row),F(b).denominator) for row,b in zip(P,rhs)]
    A=np.array([[int(v*d) for v in row] for row,d in zip(P,ds)],dtype=int)
    b=np.array([int(v*d) for v,d in zip(rhs,ds)],dtype=int)
    sol=linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=b,method="highs-ds")
    if sol.success:
        den,x=integerize(sol.x)
        assert min(x)>=0 and list(A@x)==list(den*b)
        return None
    assert sol.status==2
    # Include columns for ALL right masks when finding the separator.
    allcols=[(s,t,k) for s,t,k in product(S,range(8),(0,1,2)) if not(s&t&4 or k&(s|t))]
    extra=np.array([[int(s==r) for r in S]+[int(k==1),int(k==2)]
                    +[int(t==j) for j in range(8)]+[0] for s,t,k in allcols])
    A2=np.vstack((A.T,extra*np.array(ds)))
    dual=linprog(np.zeros(len(b)),A_ub=np.vstack((-A2,b)),b_ub=[0]*len(A2)+[-1],
                 bounds=(None,None),method="highs-ds")
    assert dual.success
    _,y=integerize(dual.x)
    assert min(A2@y)>=0 and b@y<0
    y=[v*d for v,d in zip(y,ds)]
    # A new mixing column preserves infeasibility iff its product with this
    # particular separator is nonnegative.
    return tuple(y[a:a+8]),y[-1]

def search(e,menus):
    nodes=0
    used=Counter()
    def descend(chosen,remaining):
        nonlocal nodes
        nodes+=1
        if monotonic()-start>260 or nodes>9000:
            return "limit"
        sep=mix_test(e,chosen)
        if sep is None:
            return "glues"
        w,b=sep
        split=[]
        for i in remaining:
            H=menus[i][2]
            if all(dot(w,h)>b for h in H):
                split.append(i)
        if not split:
            # There is at least one exact vertex from EACH remaining outer
            # polytope consistent with the very same separating inequality.
            return "outer obstruction"
        i=min(split,key=lambda i:(len(menus[i][2]),menus[i][0],menus[i][1]))
        used[menus[i][1]]+=1
        rem=remaining-{i}
        for h in menus[i][2]:
            result=descend(chosen+(h,),rem)
            if result!="glues":
                return result
        return "glues"
    first=min(range(len(menus)),key=lambda i:(len(menus[i][2]),menus[i][0],menus[i][1]))
    used[menus[first][1]]+=1
    for h in menus[first][2]:
        ans=descend((h,),set(range(len(menus)))-{first})
        if ans!="glues":
            return ans,nodes,used
    return "glues",nodes,used

for D in (0,1,2,4,3,5,6,7):
    if monotonic()-start>250:
        break
    close=[overlap(j,1,-1) for j in range(3) if D>>j&1]
    distinct={}
    for name,n,direct,rows in gad:
        if direct>=0 and D>>direct&1:
            continue
        Q=region(close+rows)
        if Q not in distinct or (n,name)<distinct[Q]:
            distinct[Q]=(n,name)
    menus=sorted((n,name,Q) for Q,(n,name) in distinct.items())
    ans=[]
    usage=Counter()
    nodes=0
    for i,e in enumerate(E):
        status,ct,used=search(e,menus)
        ans.append(status)
        nodes+=ct
        if status=="glues":
            usage.update(used)
        if monotonic()-start>260:
            break
    print("close-pair bits",D,"distinct completion regions",len(menus),
          "exterior indices certified",[i for i,s in enumerate(ans) if s=="glues"],
          "outside the adaptive test",[i for i,s in enumerate(ans) if s=="outer obstruction"],
          "limited",[i for i,s in enumerate(ans) if s=="limit"],
          "nodes",nodes,"gadgets in successful proof trees",dict(usage),flush=True)
print("exterior indexing",[(i,tuple(map(str,e))) for i,e in enumerate(E)])
print("A completed proof tree certifies all real completion-law choices: for"
      " nonvertex choices, mix over the Cartesian product of their vertex"
      " decompositions only if the resulting adaptive mixture still preserves"
      " the available whole-side laws. Equivalently, use separation: a common"
      " strict separator for actual choices also separates one vertex of every"
      " menu from the feasible right-law polytope, which the tree excludes."
      " Outer obstructions are not graph counterexamples.")
```
