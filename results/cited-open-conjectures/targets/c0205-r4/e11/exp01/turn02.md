```python
import sys
sys.path.insert(0,"/tmp/k4n15-z8mbof92")
from sieve import *
from functools import lru_cache

H=(1,1,2,2,14,16,16,112)
C=transpose(H,7)
print("heavy column masks",C)

# Exact prescribed-margin feasibility with the rectangle U x V forbidden.
# For s rows in U and t outside U, the largest required sum uses the
# largest margins in each class. The RHS is the max-flow cut capacity.
@lru_cache(None)
def cut_flow(du,do,dv,de):
    assert sum(du)+sum(do)==sum(dv)+sum(de)
    for s in range(len(du)+1):
        for t in range(len(do)+1):
            if sum(du[:s])+sum(do[:t]) > sum(min(t,d) for d in dv)+sum(min(s+t,d) for d in de):
                return False
    return True

def split(d,U):
    return tuple(tuple(sorted((v for i,v in enumerate(d) if bool(U>>i&1)==inside),reverse=True))
                 for inside in (True,False))

def lowmask(m,u):
    return (1<<m)-1 | (((1<<u)-1)<<4)

def exact_local(H,sp,P):
    C=transpose(H,7)
    arow=[4]*4+[5]*3
    acol=[6+(j==sp)-t.bit_count() for j,t in enumerate(C)]
    brow=[6-t.bit_count() for t in H]
    bcol=[4]*4+[5]*4
    D={}
    for (r,c),sizes in P.items():
        out=set()
        for I in range(1,256):
            if I&C[c]!=1<<r: continue
            forbid=0
            for q in takebits(I^(1<<r)): forbid |= H[q]
            for J in range(1,128):
                if J&H[r]!=1<<c or J&forbid: continue
                i=I.bit_count(); j=J.bit_count()
                for ii,jj,x,y in sizes:
                    if (ii,jj)!=(i,j): continue
                    for xm in range(max(0,x-3),min(4,x)+1):
                        xu=x-xm
                        if not cut_flow(*split(arow,lowmask(xm,xu)),*split(acol,J)): continue
                        for ym in range(max(0,y-4),min(y,4-xm)+1):
                            yu=y-ym
                            if cut_flow(*split(brow,I),*split(bcol,lowmask(ym,yu))):
                                out.add((I,J,xm,xu,ym,yu))
        D[r,c]=out
    return D

def exact_star(H,sp,D):
    D={e:set(opts) for e,opts in D.items()}
    for e,opts in D.items():
        if not opts: return None,("local",e)
    while True:
        change=False
        for side,n in [(0,8),(1,7)]:
            for v in range(n):
                es=[e for e in D if e[side]==v]
                if not es: continue
                def project(s):
                    return (s[1],s[4],s[5]) if side==0 else (s[0],s[2],s[3])
                cap=2+len(es) if side==0 else 1+len(es)-(sp==v)
                maxu=4 if side==0 else 3
                pools=[{project(s) for s in D[e]} for e in es]
                for ix,e in enumerate(es):
                    accum={(0,0,0)}
                    for k,L in enumerate(pools):
                        if k==ix: continue
                        accum={(I|J,m+p,u+q) for I,m,u in accum for J,p,q in L
                               if not I&J and m+p<=4 and u+q<=maxu and m+p+u+q<=cap}
                    keep={(I,m,u) for I,m,u in pools[ix]
                          if any(not I&J and m+p<=4 and u+q<=maxu and m+p+u+q<=cap
                                 for J,p,q in accum)}
                    new={s for s in D[e] if project(s) in keep}
                    if not new: return None,("tail" if side==0 else "head",v,e)
                    if len(new)!=len(D[e]): change=True; D[e]=new
        if not change: return D,None

for sp in range(7):
    P=pack(H,domains(H,4),[6]*8,[6+(j==sp) for j in range(7)])
    if not P:
        print("degree-7 column",sp,"fails size packing")
        continue
    L=exact_local(H,sp,P)
    Z,why=exact_star(H,sp,L)
    print("degree-7 column",sp,"size domains",list(map(len,P.values())),
          "exact local orbit counts",[(e,len(opts)) for e,opts in L.items()],
          "star result",why if why else list(map(len,Z.values())),flush=True)
print("distinct exact margin tests",cut_flow.cache_info())
```
