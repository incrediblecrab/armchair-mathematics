```python
from pathlib import Path
import sys
work = next(Path(".").glob("sigma_frontier_*/screen.py")).resolve().parent
sys.path.insert(0,str(work))
from screen import *

def coupled(V,r,mode,den=5):
    V=[np.array(p,dtype=float) for p in V]
    R=float(r); rate=np.array([1.,R])
    sides=list(zip(V,np.roll(V,-1,axis=0)-V))
    pts=[]
    def add(x):
        pts.append(tuple(x))
    def cut(a,d,b,e):
        c=cross(d,e)
        if abs(c)<1e-13: return None
        return cross(b-a,e)/c,cross(b-a,d)/c
    def add_hub(x):
        for a,d in sides:
            z=cut(x,-rate*x,a,d)
            if z and z[0]>1e-9 and 1e-9<z[1]<1-1e-9:
                add(a+z[1]*d)
    def leaves(h):
        for a,d in sides:
            A=(R-1)*d[0]*d[1]
            B=cross(d,rate*a)+cross(a-h,rate*d)
            C=cross(a-h,rate*a)
            for t in np.roots([A,B,C]):
                if abs(t.imag)<1e-12 and 1e-9<t.real<1-1e-9:
                    x=a+t.real*d
                    if (x-h)@(rate*x)>0: add(x)
    sampled=[]
    specials=[]
    for a,d in sides:
        for i in range(1,den):
            x=a+d*(i/den)
            add(x); sampled.append(x)
        for c,h in ((a[0],d[0]),(a[1],d[1]),(cross(d,rate*a),cross(d,rate*d))):
            if h!=0 and 0<-c/h<1:
                specials.append(a-d*(c/h))
    if mode==0:
        for x in sampled+specials: add_hub(x)
        for x in specials: leaves(x)
    elif mode==1:
        for x in sampled+specials: leaves(x)
        for x in specials: add_hub(x)
    else:
        for x in sampled+specials: add_hub(x)
        # Feasible interior hubs at positive intersections of the inward load rays.
        for x,y in itertools.combinations(sampled+specials,2):
            z=cut(x,-rate*x,y,-rate*y)
            if not z or min(z)<1e-9: continue
            h=x-z[0]*rate*x
            if all(cross(d,h-a)>1e-8 for a,d in sides): add(h)
    for x in V:
        for a,d in sides:
            if d[0] and 0<(t:=(x[0]-a[0])/d[0])<1: add(a+t*d)
    for a,d in sides:
        add((2*a+d)/3)
        add(.75*a)
    return pts

def tightsearch(seed,seconds):
    rng=np.random.default_rng(seed)
    rates=list(map(F,["11/10","4/3","7/4","9/4","13/5","10/3","9/2","13/2",
                       "19/2","15","32","64"]))
    begin=time.monotonic(); trials=done=failed=nchecks=0
    worst=None; hits=[]; bymode=[0,0,0]; maxnodes=0
    while time.monotonic()-begin<seconds and len(hits)<4:
        V=polygon(rng,trials)
        r=rates[int(rng.integers(len(rates)))]
        mode=trials%3; trials+=1
        S=dictionary(V,r); scale=np.max(np.abs(V),axis=0)
        M=Model(np.array(S)/scale,r)
        try:
            ns=frontier(M)
            # Favor frontiers not just the segment joining the axis-pair moments.
            if len(ns)<=3 and all(max(p)<1e-5 or min(p)<1e-8 for w,p in ns[:2]):
                if trials%17: continue
            pts=list(S)
            for y in coupled(V,r,mode):
                if not any(max(abs(y[i]-s[i]) for i in (0,1))<2e-8 for s in pts):
                    pts.append(y)
            T=Model(np.asarray(pts)/scale,r)
            for w,p in ns:
                q,z=T.support(w)
                gap=float(np.dot(w,q-p)); nchecks+=1
                rec=(gap,V,str(r),mode,w,tuple(p),tuple(q),len(S),len(pts))
                if worst is None or gap>worst[0]: worst=rec
                if gap>1e-7:
                    support=np.flatnonzero(z.x[:T.n]>1e-8)
                    hits.append((rec,[(int(i),pts[i],z.x[i]) for i in support]))
                    break
            maxnodes=max(maxnodes,T.n); done+=1; bymode[mode]+=1
        except ArithmeticError: failed+=1
    print("sampled, enriched, by mode, normals solved, LP failures, max sites:",
          trials,done,bymode,nchecks,failed,maxnodes)
    print("hits:",hits if hits else "none")
    print("largest difference:",worst)

tightsearch(8003991,215)
```
