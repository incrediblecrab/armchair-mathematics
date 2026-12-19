```python
from pathlib import Path
import sys
work = Path("iu12-pdvi_a4a").resolve()
sys.path.insert(0, str(work))
from iu import *

src = r'''
from iu import *
from scipy.optimize import linprog

@cache
def coeff(h,d,e,r,s):
    return tuple(C(d,a-r)*C(e,b-s) for a,b in types(h))

def section_keys(p,q,level):
    def dims(m):
        if level==0: return (m,)
        if level==1: return sorted({0,min(2,m),m//2,m})
        return range(m+1)
    return [(d,e,r,s) for r,s in ((0,1),(1,0),(0,2),(1,1),(2,0))
            if r<=p and s<=q for d in dims(p-r) for e in dims(q-s)]

def sec_lp(h,p,q,keys,bound,boxes=None):
    target=P(h,p,q)
    w=coeff(h,p,q,0,0)
    if boxes is None:
        boxes=[min(N(h,a+b),bound(h-2*(a+b),2*a,2*b)) if a+b else 1<<h
               for a,b in types(h)]
    boxes=[B if wi else 0 for wi,B in zip(w,boxes)]
    rows=[]
    rhs=[]
    used=[]
    for d,e,r,s in keys:
        v=coeff(h,d,e,r,s)
        z=bound(h-2*(r+s),d+2*r,e+2*s)
        if sum(B*c for B,c in zip(boxes,v))>z:
            rows.append(v)
            rhs.append(z)
            used.append((d,e,r,s))
    trivial=sum(B*wi for B,wi in zip(boxes,w))
    if not rows or trivial<=target: return trivial,[],None
    # In the LP the variables are fractions of their box capacities.
    v=np.asarray(rows,dtype=float)*boxes
    z=np.asarray(rhs,dtype=float)
    obj=np.asarray(w,dtype=float)*boxes/target
    res=linprog(-obj,A_ub=v/z[:,None],b_ub=np.ones(len(z)),
                bounds=(0,1),method="highs-ds")
    if not res.success: raise RuntimeError(res.message)
    den=1<<40
    dual=[max(0,round(float(x)*target*den/b)) for x,b in zip(-res.ineqlin.marginals,rhs)]
    active=[(y,row,b,k) for y,row,b,k in zip(dual,rows,rhs,used) if y]
    # Every upper bound used for a decision is recomputed in Python integers.
    ub=(sum(y*b for y,row,b,k in active)+sum(B*max(0,den*wi-sum(y*row[i] for y,row,b,k in active))
                                             for i,(B,wi) in enumerate(zip(boxes,w))))//den
    return min(trivial,ub),[k for y,row,b,k in active],res.x*np.array(boxes)
'''
(work/"sec.py").write_text(src)
from sec import *

pairs=[tuple(map(int,t)) for t in np.load(work/"filter.npz")["remaining"]]
for label,bnd in (("certified_recursive",upper),("diagnostic_assuming_lower_products",P)):
    left=pairs[:]
    for level in (0,1):
        nextleft=[]
        for p,q in left:
            u,_,_=sec_lp(12,p,q,section_keys(p,q,level),bnd)
            if u>P(12,p,q): nextleft.append((p,q))
        print(label,"section level",level,"in",len(left),"out",len(nextleft),
              "max q",max((q for p,q in nextleft),default=0),flush=True)
        left=nextleft
    np.save(work/(label+".npy"),np.array(left,dtype=int))
    print("first unresolved",left[:16],flush=True)
for p,q in ((2,2),(2,3),(3,3),(5,5),(10,10),(20,30)):
    u,k,_=sec_lp(12,p,q,section_keys(p,q,1),upper)
    print("p,q, product, certified section bound, active rows:",p,q,P(12,p,q),u,k,flush=True)
```
