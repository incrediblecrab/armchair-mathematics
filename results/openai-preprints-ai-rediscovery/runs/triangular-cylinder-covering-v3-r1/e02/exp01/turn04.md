```python
from fractions import Fraction as Q
from itertools import combinations
from math import sqrt

# Coordinates (t,p,q): |p| <= t, |q| <= 1-t;
# physical lengths of coordinate vectors: (2,sqrt(2),sqrt(2)).
T = [(1,1,0),(1,-1,0),(0,0,1),(0,0,-1)]
F = [(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1)]
metric_inv = [Q(1,4),Q(1,2),Q(1,2)]
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def gram(x,y):
    return sum(a*b*c for a,b,c in zip(x,y,metric_inv))
def piece(h):
    h = list(map(Q,h))
    f = ((h[0]+h[1]-h[2]-h[3])/2,(h[0]-h[1])/2,(h[2]-h[3])/2)
    X = [T[i] for i in range(4) if h[i]>=0]
    for i,j in combinations(range(4),2):
        if h[i]*h[j]<0:
            X.append(tuple((h[i]*y-h[j]*x)/(h[i]-h[j]) for x,y in zip(T[i],T[j])))
    return X,F+[f]
def cost(h,k,trace=False):
    # Positive side; slice height t+k*p, so the long edge at t=0 stays horizontal.
    n = (1,k,0)
    X,fs = piece(h)
    H = [dot(x,n) for x in X]
    V = [[dot(x,f) for x in X] for f in fs]
    densq = [2*(gram(f,f)*gram(n,n)-gram(f,n)**2) for f in fs]
    labels = ['p+','p-','q+','q-','cut']
    heights = sorted(set(H))
    total,record = 0.,[]
    for a,b in zip(heights,heights[1:]):
        ij = [(i,j) for i in range(len(X)) for j in range(len(X)) if H[i]<=a<b<=H[j]]
        lines=[]
        for l,(v,d) in enumerate(zip(V,densq)):
            if not d: continue
            def span(t):
                z = [v[i]+(v[j]-v[i])*Q(t-H[i],H[j]-H[i]) for i,j in ij]
                return max(z)-min(z)
            lines.append((float(span(a))/sqrt(d),float(span(b))/sqrt(d),l))
        cuts={0.,1.}
        for (u,v,_),(w,z,_) in combinations(lines,2):
            if (u-w)*(v-z)<0:
                cuts.add((u-w)/((u-w)-(v-z)))
        cuts=sorted(cuts)
        out=[]
        for L,R in zip(cuts,cuts[1:]):
            m=(L+R)/2
            y,l=min(((1-m)*u+m*v,l) for u,v,l in lines)
            total+=float(b-a)*(R-L)*y
            if R-L>1e-10 and (not out or out[-1]!=labels[l]):
                out.append(labels[l])
        record.append((str(a),str(b),out))
    return (total,record) if trace else total
def slopes(h):
    X,_=piece(h)
    return sorted({Q(x[0]-y[0],y[1]-x[1]) for x,y in combinations(X,2) if x[1]!=y[1]} | {Q(0)})
def both(a,b,c,d):
    # h=(-a,-b,c,d); swap endpoint pairs and t -> 1-t for complementary piece.
    hs=[(-a,-b,c,d),(-d,-c,b,a)]
    res=[]
    for h in hs:
        best=min((cost(h,k),abs(k),k) for k in slopes(h))
        res.append((best[0],best[2]))
    return sum(x[0] for x in res),res
for b in (Q(1,4),Q(1,2),Q(3,4),Q(7,8),Q(15,16)):
    h=(-1,-b,b,1)
    ranked=sorted((cost(h,k),k) for k in slopes(h))
    v,k=ranked[0]
    print("symmetric b =",b,"ratio",2*v,"slope",k,
          "runner-up",ranked[1],"trace",cost(h,k,True)[1])
for A,B,C,D in [(1,0,0,1),(2,0,0,1),(1,0,0,2),
                 (2,0,1,0),(2,0,0,0),(3,1,0,2),(4,2,0,1),(5,0,0,1)]:
    print("near middle perturbation",A,B,C,D)
    for n in (16,64,256,1024):
        t=Q(1,n)
        r,res=both(1+A*t,1+B*t,1+C*t,1+D*t)
        print(n,"excess/eps^2",round((r-1)*n*n,8),
              "slopes/eps",*[round(float(k)*n,6) for v,k in res])
```
