```python
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

# Each interval is (center at t=0, velocity, width).
# All geometry, including the upper-envelope integration, is rational.
def endpoints(I):
    c,p,w = I
    return ((c-w/2,p),(c+w/2,p))

def lengths(t, bands, menus):
    X,Y=1+t,1-t
    def atoms(groups,L):
        events={}
        for i,G in enumerate(groups):
            for c,p,w in G:
                a=max(-L/2,c+p*t-w/2)
                b=min(L/2,c+p*t+w/2)
                if a>=b: continue
                for z,sgn in ((a,1),(b,-1)):
                    events.setdefault(z,[0,0])[i]+=sgn
        lens=[F(0)]*4
        n=[0,0]
        last=F(0)
        for z,delta in sorted(events.items()):
            lens[(n[0]>0)+2*(n[1]>0)]+=z-last
            n=[a+b for a,b in zip(n,delta)]
            last=z
        return lens[1:]
    a,b,d=atoms(menus,X)
    e,f,g=atoms([[v] for v in bands],Y)
    M=max(X,Y)
    return [F(0),a+d+e+g-M,b+d+f+g-M,a+b+d+g-M,d+e+f+g-M]

def saving(bands,menus):
    ts={F(-1),F(0),F(1)}
    for side,intervals in [(1,sum(menus,[])),(-1,bands)]:
        lines=[(F(-1,2),F(-side,2)),(F(1,2),F(side,2))]
        for I in intervals: lines.extend(endpoints(I))
        for (c,p),(d,q) in combinations(lines,2):
            if p==q: continue
            t=(c-d)/(q-p)
            if -1<t<1: ts.add(t)
    ts=sorted(ts)
    vals=[lengths(t,bands,menus) for t in ts]
    ans=F(0)
    for t,u,a,b in zip(ts,ts[1:],vals,vals[1:]):
        if max(a)==max(b)==0: continue
        if any(x==max(a) and y==max(b) for x,y in zip(a,b)):
            ans+=(u-t)*(max(a)+max(b))/2
            continue
        xs={F(0),F(1)}
        for i,j in combinations(range(5),2):
            A=a[i]-a[j]; B=b[i]-b[j]
            if A*B<0: xs.add(A/(A-B))
        xs=sorted(xs)
        ys=[max(x+s*(y-x) for x,y in zip(a,b)) for s in xs]
        ans+=(u-t)*sum((v-s)*(y+z)/2 for s,v,y,z in zip(xs,xs[1:],ys,ys[1:]))
    return ans

def price_bounds(bands,menus):
    lo=hi=F(0)
    scale=10**14
    for (_,q,h),G in zip(bands,menus):
        for _,p,w in G:
            v=(w*h)**2/(F(1,2)+p*p+q*q)
            k=isqrt(v.numerator*scale**2//v.denominator)
            lo+=F(k,scale)
            hi+=F(k+1,scale)
    return lo,hi

def family(n,q1,q2,phase,split):
    p=F(n); w=1/p
    T=1/(p+F(1,2))
    h=(1+T)/2
    bands=[((h-1)/2+phase,q1,h),((1-h)/2-phase,q2,h)]
    G=[]
    for j in range(2):
        speed=p+j*w
        if split==0:
            G.append([(F(1,2),speed,w)])
        elif split==1:
            G.append([(F(1,2)-w/4,speed,w/2),(F(1,2)+w/4,speed+w,w/2)])
        elif split==2:
            G.append([(F(1,2)-w/4,speed,w/2),(-F(1,2)+w/4,-speed,w/2)])
        elif split==3:
            G.append([(F(1,2)-w/4,speed,w/2),(-F(1,2)+w/4,-speed*(1+j*w),w/2)])
    return bands,G

B,G=family(4,F(1,2),F(-1,2),0,0)
assert saving(B,G)==F(28223,596160)
for n in (4,12,32):
    best=[None]*4
    for q1,q2 in [(F(1,2),F(-1,2)),(F(1),F(-1)),(F(-1,2),F(1,2)),
                  (F(3,2),F(0)),(F(2),F(-1)),(F(n,4),F(-n,4))]:
        for phase in (F(0),F(1,4*n),F(-1,4*n)):
            for split in range(4):
                B,G=family(n,q1,q2,phase,split)
                d=saving(B,G)
                lo,hi=price_bounds(B,G)
                r=d/lo
                if best[split] is None or r>best[split][0]:
                    best[split]=(r,q1,q2,phase,d)
    print(n,[(round(float(r),9),str(q),str(s),str(f),str(d)) for r,q,s,f,d in best])
```
