```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
from random import Random

# A negative unary top need not obstruct the graphic proof. Keep only the
# coarse S and U choices of each marked label. A regular S choice of s
# opens one 12-edge, a distinguished U choice opens one 45-edge, and
# an 18 choice of t opens one 03-edge. A deficit of D identical unary
# factors can be deleted from D open edges COMMON to the two copies.
# Which common labels to delete depends only on the unoriented fiber.
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def unit(j,d): return tuple(int(k==j) for k in range(d))
Z=(0,)*6
w,u,v,s,t,e=(unit(j,6) for j in range(6))
J=(s,add(s,e),t)
bases=((Z,u,v),(w,add(e,v),add(e,s),add(add(u,e),s)),
       (*(add(w,x) for x in J),add(add(e,t),v)),
       (Z,e,v,add(e,v),*(add(x,u) for x in J)),
       (v,add(e,v),*J,*(add(x,u) for x in J)),(Z,v,add(u,s),add(u,t)))
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def rawpoly(P):
    raw={Z:1}
    for power,b in zip(P,bases):
        for _ in range(power):
            out=Counter()
            for x,h in raw.items():
                for y in b: out[add(x,y)]+=h
            raw=out
    return raw

def coarse(P):
    A,m,n,B,c,F=P
    # (defect, h, k, j, p, eligible B_s, c_s, F_s, m_U, c_U, F_t).
    # Aggregating equal coarse states preserves the binomial products.
    layers={(0,)*11:1}
    for j,power in enumerate((m,B,c,F)):
        states=[(0,)*11]
        for is_s in ((1,) if j==0 else (0,1)):
            for ku in ((0,1) if j in (0,2) else (0,)):
                states.append((1,is_s,ku,int(j in (0,2)),int(j==0),
                               int(is_s and j==1),int(is_s and j==2),int(is_s and j==3),
                               int(not ku and j==0),int(not ku and j==2),int(not is_s and j==3)))
        for _ in range(power):
            out=Counter()
            for x,h in layers.items():
                for y in states: out[add(x,y)]+=h
            layers=out
    byK=defaultdict(list)
    for x,wt in layers.items(): byK[x[0]].append((x[1:],wt))
    return byK

def extraction(P,byK,i,load):
    A,m,n,B,c,F=P
    a,b,g,d,f=load
    N=m+n
    K=g+d-n
    T=(N-g,A+B+F-a,B+c+n-d)
    V=b-(N-i)-c
    E=f-(N-i)
    signatures=[set(),set(),set()]
    baseline=0
    for (h,k,j,p,bs,cs,fs,mu,cu,ft),wt in byK[K]:
        mult=(C(n,g-h)*C(A,a-K+k)*C(T[0]+bs+cs+fs,i-g+h)
              *C(T[1]+mu+cu,V+j)*C(T[2]+ft,E))
        if not mult: continue
        baseline+=mult*wt
        for idx,x in enumerate(((bs,cs,fs),(mu,cu),(ft,))):
            if T[idx]<0: signatures[idx].add(x)
    return baseline,signatures

def antichain(xs):
    keep=[]
    for x in sorted(xs,key=sum):
        if not any(all(a<=b for a,b in zip(y,x)) for y in keep):
            keep.append(x)
    return keep

def common_min(X,Y,sizes):
    return min(sum(max(0,a+b-c) for a,b,c in zip(x,y,sizes))
               for x in antichain(X) for y in antichain(Y))

shifts=((-1,-1,0,0,0,0),(-1,0,0,-1,0,-1),(0,0,-1,-1,-1,-2),
        (0,-1,0,0,-1,-1),(0,0,-1,0,-1,-1),(-1,-1,1,0,0,0))
def center(P,i,load):
    I,U,V,S,T,E=(z+sum(p*a[j] for p,a in zip(P,shifts)) for j,z in enumerate((i,*load)))
    return U,I+V,-U-V+T,S,E-S-T,T

rng=Random(311075)
for P in ((1,3,4,1,2,1),(2,2,2,2,2,2),(1,1,1,1,1,6),(0,2,1,0,4,3),
          (2,1,1,3,2,3)):
    A,m,n,B,c,F=P
    raw=rawpoly(P)
    coarse_data=coarse(P)
    groups=defaultdict(list)
    for (l,*load),L in raw.items():
        R=raw.get((l+2,*load),0)
        if not R: continue
        a,b,g,d,f=load
        M=raw.get((l+1,*load),0)
        if M*M<L*R:
            print("FULL REVERSAL",P,center(P,l+1,load),(L,M,R),flush=True)
            raise SystemExit
        top=m+n-g,A+B+F-a,B+c+n-d
        neg=tuple(k for k in range(3) if top[k]<0)
        if neg: groups[neg].append((l+1,tuple(load),top,(L,M,R)))
    for neg,cases in sorted(groups.items()):
        selected=cases if len(cases)<=450 else rng.sample(cases,450)
        cnt=Counter()
        first={}
        for i,load,top,(L,M,R) in selected:
            x,lset=extraction(P,coarse_data,i-1,load)
            y,rset=extraction(P,coarse_data,i+1,load)
            z,_=extraction(P,coarse_data,i,load)
            assert (x,z,y)==(L,M,R)
            mins={j:common_min(lset[j],rset[j],((B,c,F),(m,c),(F,))[j]) for j in neg}
            ok=all(mins[j]>=-top[j] for j in neg)
            cnt["common reserve certifies" if ok else "unresolved"]+=1
            first.setdefault(ok,(i,load,top,mins,(L,M,R)))
        print("powers",P,"negative indices",neg,"population",len(cases),
              "checked",len(selected),dict(cnt),"examples",first,flush=True)
```
