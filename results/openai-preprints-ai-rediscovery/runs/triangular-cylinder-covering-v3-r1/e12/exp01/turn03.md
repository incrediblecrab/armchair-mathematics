```python
import itertools as it
import numpy as np
from fractions import Fraction as F
from collections import defaultdict
from functools import lru_cache
from math import sqrt
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Also cut at x-y=0 and x+y=0: these are precisely the t'=1/2
# breakplanes for the other two opposite-edge matchings.
H=F(1,2)
def cells(nt):
    out=[]
    for i,j,k,sg,sh in it.product(range(nt),range(2),range(2),(-1,1),(-1,1)):
        lo,hi=i/nt,(i+1)/nt
        l,r=j/2-.5,(j+1)/2-.5
        d,u=k/2-.5,(k+1)/2-.5
        planes=np.array([[-1,0,0,-lo],[1,0,0,hi],[-l,-1,0,-l],[r,1,0,r],
                         [d,0,-1,0],[-u,0,1,0],[0,sg,sg,0],[0,sh,-sh,0]])
        T=planes[np.array(list(it.combinations(range(8),3)))]
        T=T[np.abs(np.linalg.det(T[:,:,:3]))>1e-10]
        pts=np.linalg.solve(T[:,:,:3],T[:,:,3:])[:,:,0]
        pts=np.unique(np.round(pts[(pts@planes[:,:3].T<=planes[:,3]+1e-9).all(axis=1)],12),axis=0)
        if len(pts)>=4 and np.linalg.matrix_rank(pts[1:]-pts[0],tol=1e-9)==3:
            out.append(pts)
    return out

def hull(ps):
    ps=sorted(set(map(tuple,np.round(ps,11))))
    def half(seq):
        a=[]
        for x,y in seq:
            while len(a)>=2:
                (l,d),(r,u)=a[-2:]
                if (r-l)*(y-d)-(u-d)*(x-l)>1e-11: break
                a.pop()
            a.append((x,y))
        return a
    return half(ps)[:-1]+half(reversed(ps))[:-1]

def atoms(cs,axis):
    lines=defaultdict(list)
    breaks=set()
    polyareas=[]
    for i,cell in enumerate(cs):
        t,x,y=cell.T
        ps=hull(np.column_stack((t,y) if axis=='u' else (t,x) if axis=='v'
                    else (x-float(axis[0])*t,y-float(axis[1])*t)))
        ar=0.
        for (l,d),(r,u) in zip(ps,ps[1:]+ps[:1]):
            ar+=l*u-r*d
            breaks.update((l,r))
            if abs(r-l)<1e-10: continue
            m=(u-d)/(r-l)
            lines[round(m,9),round(d-m*l,9)].append((min(l,r),max(l,r),1<<i))
        polyareas.append(ar/2)
    seg=[(m,b,min(e[0] for e in es),max(e[1] for e in es)) for (m,b),es in lines.items()]
    for (m,b,l,r),(M,B,L,R) in it.combinations(seg,2):
        if abs(m-M)<1e-10: continue
        x=(B-b)/(m-M)
        if max(l,L)<x<min(r,R): breaks.add(round(x,10))
    breaks=sorted(breaks)
    at=defaultdict(float)
    for l,r in zip(breaks,breaks[1:]):
        if r-l<1e-10: continue
        x=(l+r)/2
        events=[]
        for (m,b),es in lines.items():
            f=0
            for L,R,bit in es:
                if L<x<R: f^=bit
            if f: events.append((m*x+b,f))
        mask=0; prev=0.
        for y,f in sorted(events):
            if mask: at[mask]+=(r-l)*(y-prev)
            prev=y; mask^=f
        assert not mask
    assert max(abs(sum(v for m,v in at.items() if m>>i&1)-a)
               for i,a in enumerate(polyareas))<2e-8
    w=1. if isinstance(axis,str) else 1/sqrt(float(H+axis[0]**2+axis[1]**2))
    return [(m,w*v) for m,v in at.items() if v>1e-13]

def screen(axes):
    ds=[(-1,1,0,0),(0,0,-1,1)]+[(-H-p,-H+p,H-q,H+q) for p,q in axes]
    for i,j,k,l in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        ps=[(F(d[j]-d[i])/(2*t),F(d[l]-d[k])/(2*t))
            for d in ds if (t:=d[k]+d[l])!=0]
        det=lambda a,b:a[0]*b[1]-a[1]*b[0]
        if not any(det(a,b) for a in ps for b in ps): return False
        for a in ps:
            if a==(0,0): continue
            v=[det(a,b) for b in ps]
            if min(v)>=0 or max(v)<=0: return False
    return True

# Charnes-Cooper LP: normalize oblique cost to one, replace each assignment
# simplex sum=1 by sum=lambda, maximize lambda/4 minus horizontal cost.
# Optimum = largest fractional horizontal saving per oblique expenditure.
def ratio(n,menus):
    k=len(menus); lam=n*k
    obj=[0.]*lam+[-.25]
    R=[]; C=[]; V=[]; er=[]; ec=[]; ev=[]; row=0
    for i in range(n):
        er.extend([i]*(k+1)); ec.extend([a*n+i for a in range(k)]+[lam]); ev.extend([1.]*k+[-1.])
    for a,menu in enumerate(menus):
        for mask,price in menu:
            z=len(obj); obj.append(price if a<2 else 0.)
            if a>=2: er.append(n); ec.append(z); ev.append(price)
            while mask:
                b=mask&-mask; mask^=b
                R.extend((row,row)); C.extend((a*n+b.bit_length()-1,z)); V.extend((1.,-1.)); row+=1
    ub=coo_matrix((V,(R,C)),shape=(row,len(obj))).tocsr()
    eq=coo_matrix((ev,(er,ec)),shape=(n+1,len(obj))).tocsr()
    res=linprog(obj,A_ub=ub,b_ub=np.zeros(row),A_eq=eq,b_eq=np.r_[np.zeros(n),1.],
                bounds=(0,None),method='highs',options={'dual_feasibility_tolerance':1e-9,
                'primal_feasibility_tolerance':1e-9})
    if not res.success: return res.message
    return -res.fun

def menu(a,b,c):
    return ((H+a,H-a),(-H+b,-H-b),(-H+c,H+c))
cases=list(it.product([F(1,32),F(1,8),F(3,8)],[-F(1,8),F(0),F(1,8)],
                       [-F(1,8),F(0),F(1,8)]))
passed=[z for z in cases if screen(menu(*z))]
print("three-matching survivors",len(passed),"of",len(cases),flush=True)
for nt in (2,4,6):
    cs=cells(nt)
    @lru_cache(None)
    def get(ax): return atoms(cs,ax)
    def fit(z): return ratio(len(cs),[get(a) for a in ('u','v',*menu(*z))])
    zero=fit((0,0,0))
    assert isinstance(zero,float) and abs(zero-1)<1e-6,zero
    vals=[(fit(z),tuple(str(x) for x in z)) for z in passed]
    bad=[v for v in vals if not isinstance(v[0],float)]
    ok=sorted([v for v in vals if isinstance(v[0],float)],reverse=True)
    print("cells",len(cs),"edge control",zero,"errors",bad[:2],"best",ok[:6],
          "original tilt",fit((F(1,8),0,0)),flush=True)
```
