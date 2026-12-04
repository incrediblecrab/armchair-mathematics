```python
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix

# In (x,s,w), V=4/3. A quotient rectangle of area d costs
# d/|Lv| after dividing out |det L|; the target is 2.
def hull(ps):
    ps = sorted(set(ps))
    def half(ps):
        h = []
        for p in ps:
            while len(h) >= 2:
                a,b=h[-2:]
                if (b[0]-a[0])*(p[1]-a[1]) > (b[1]-a[1])*(p[0]-a[0]):
                    break
                h.pop()
            h.append(p)
        return h
    return half(ps)[:-1]+half(ps[::-1])[:-1]

def clip(ps,j,c,t):
    out=[]
    for p,q in zip(ps,ps[1:]+ps[:1]):
        a=t*(p[j]-c); b=t*(q[j]-c)
        if a>=0: out.append(p)
        if a*b<0:
            out.append(tuple((a*v-b*u)/(a-b) for u,v in zip(p,q)))
    return out

S,W='S','W'
T=[(F(1),F(1),F(0)),(F(1),F(-1),F(0)),
   (F(-1),F(0),F(1)),(F(-1),F(0),F(-1))]
def image(d,x,s,w):
    if d==S: return x,w
    if d==W: return x,s
    k,l=d
    return s-k*x,w-l*x

def arrangement(n,tilts):
    ds=[S,W]+tilts
    ks={F(0)}|{k for k,l in tilts}
    ls={F(0)}|{l for k,l in tilts}
    grid=[F(i,n) for i in range(-2*n,2*n+1)]
    def lines(slopes,sgn):
        return sorted({(k,b) for k in slopes for b in grid} |
                      {(sgn*F(t,2),F(t,2)) for t in [-1,1]})
    sl=lines(ks,1); wl=lines(ls,-1)
    events={x for x in grid if -1<=x<=1}
    for lineset in [sl,wl]:
        for (u,p),(v,q) in combinations(lineset,2):
            if u!=v:
                z=(p-q)/(v-u)
                if -1<z<1: events.add(z)
    events=sorted(events)
    cols={}; rowset=set()
    for x0,x1 in zip(events,events[1:]):
        x=(x0+x1)/2
        def strips(lineset,lim,slopes):
            ys=sorted({a*x+b for a,b in lineset if -lim<=a*x+b<=lim})
            return [{k:int((n*((p+q)/2-k*x))//1) for k in slopes}
                    for p,q in zip(ys,ys[1:])]
        st= strips(sl,(1+x)/2,ks); wt=strips(wl,(1-x)/2,ls)
        ix=int((n*x)//1)
        for sy,wz in product(st,wt):
            keys=[(S,ix,wz[0]),(W,ix,sy[0])]+[(d,sy[d[0]],wz[d[1]]) for d in tilts]
            rowset.add(tuple(cols.setdefault(key,len(cols)) for key in keys))
    rows=sorted(rowset)
    shadows={d:hull([image(d,*p) for p in T]) for d in ds}
    areas=[]
    for (d,i,j) in cols:
        p=shadows[d]
        for t,h in enumerate((i,j)):
            p=clip(clip(p,t,F(h,n),1),t,F(h+1,n),-1)
        a=abs(sum(x*v-y*u for (x,y),(u,v) in zip(p,p[1:]+p[:1])))/2
        assert a>0
        areas.append(a)
    A=csr_matrix((np.ones(len(rows)*len(ds)),np.array(rows).ravel(),
                  np.arange(0,(len(rows)+1)*len(ds),len(ds))),shape=(len(rows),len(cols)))
    return A,list(cols),areas

def lens(d,a,b):
    if d==S: return a/4
    if d==W: return b/4
    k,l=map(float,d)
    return (4-a-b)/16+a*k*k/4+b*l*l/4

def experiment(n,tilts):
    A,keys,areas=arrangement(n,tilts)
    print("grid",n,"axes",2+len(tilts),"chambers (distinct rows)",A.shape,flush=True)
    dlist=[d for d,i,j in keys]; areas=np.array(areas,float)
    options=list(dict.fromkeys(dlist))
    labels=np.array([options.index(d) for d in dlist])
    def C(a,b): return 1/np.sqrt([lens(d,a,b) for d in options])
    for start in [(1,1),(.4,.8),(.1,.1)]:
        a,b=start
        for it in range(5):
            c=areas*C(a,b)[labels]
            out=linprog(c,A_ub=-A,b_ub=-np.ones(A.shape[0]),bounds=(0,None),method="highs")
            assert out.success, out.message
            weights=np.bincount(labels,weights=areas*out.x,minlength=len(options))
            best=minimize(lambda t: weights@C(*t),[a,b],bounds=[(1e-8,1)]*2,tol=1e-11)
            print("  a,b",round(a,5),round(b,5),"LP",round(out.fun,8),
                  "metric step",round(best.fun,8),"fractional vars",
                  sum((1e-7<out.x)&(out.x<1-1e-7)),flush=True)
            if np.linalg.norm(best.x-[a,b])<1e-5: break
            a,b=best.x

f=F(1,2); g=F(1,4)
tilts=[(k,l) for k,l in product([0,f,-f],repeat=2) if k or l]
tilts += [(k,l) for k,l in product([g,-g],[f,-f])]
experiment(2,tilts)
experiment(4,tilts)
```
