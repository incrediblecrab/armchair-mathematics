```python
from itertools import combinations, permutations
from collections import defaultdict
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Low tallest-plane shards: a joint upper bound for the Euler loss from
# the eight point stars. Every volume is retained at this first sieve.
# Bounds are certified by integer dual multiplication, not solver status.
def mask(s): return sum(1<<(int(c)-1) for c in s)
def sub(s,t): return s&t==s
P=[1<<i for i in range(8)]
pairs=list(map(mask,("15","26","37","48")))
quads={s|t for s,t in combinations(pairs,2)}-{mask("1357")}
planes=sorted(quads|{sum(t) for t in combinations(P,3) if not any(sub(sum(t),h) for h in quads)})
def image(s,f):return sum(1<<f[i] for i in range(8) if s>>i&1)
aut=[f for f in permutations(range(8)) if {image(s,f) for s in quads}==quads]
def C2(t):return t*(t-1)//2
def C3(t):return t*(t-1)*(t-2)//6
def star(p,m):
    others=[q for q in P if q!=p]
    blocks=[h for h in planes if h&p]
    n=len(blocks)
    J=[[i for i,q in enumerate(others) if h&q] for h in blocks]
    through=[[j for j,inds in enumerate(J) if i in inds] for i in range(7)]
    k=[len(js) for js in through]
    stab=[tuple(others.index(image(q,f)) for q in others) for f in aut if image(p,f)==p]
    # Variables t_H and z_i. t>=0, z>=0, sum z<=Q,
    # t_H<=z(H), sum_{H containing i}t_H<=Q. All omitted cuts relax.
    A=np.zeros((n+8, n+7),dtype=np.int64)
    A[0,n:]=1
    for j,I in enumerate(J):
        A[1+j,j]=1
        for i in I:A[1+j,n+i]=-1;A[1+n+i,j]=1
    seen=set()
    def gen(b):
        i=len(b)
        if i==7:
            if b in seen:return
            seen.update(tuple(b[j] for j in g) for g in stab)
            yield b;return
        ub=min([m,13-sum(b)]+[m-sum(b[l] for l in J[j] if l<i) for j in through[i]])
        for t in range(ub+1): yield from gen(b+(t,))
    worst={};typ=defaultdict(lambda:-10**9); count=0
    # Loss = constant-P. Unweighted: assign each plane loss equally
    # to its points, each line loss equally to its endpoints (signed).
    # Weighted: use empty-interval y, y(E)=13, y(F)>=height(F);
    # allocate positive losses using (y_i+s)/(height(F)+s*|F|).
    for b in gen(()):
        count+=1
        Q=13-sum(b)
        d=[sum(b[i] for i in I) for I in J]
        upper=[min(Q,m-v) for v in d]
        rhs=np.array([Q]+[0]*n+[Q]*7,dtype=np.int64)
        up=np.array(upper+[Q]*7,dtype=np.int64)
        for s in (-1,0,1):
            # Scale all rational coefficients conservatively by rounding
            # upwards. z coefficients are zero. Chords majorize the convex
            # plane cost and (for weighted loss) the positive part of line cost.
            def plane(j,c):
                if not C3(c):return F(0)
                den=len(J[j])+1 if s<0 else c+s*(len(J[j])+1)
                return F(C3(c),den)
            def line(i,delta):
                v=(delta-1)*C2(b[i])-(k[i]-1)*C3(b[i])
                if s<0:return F(v,2)
                return F(max(v,0),b[i]+2*s) if v>0 else F(0)
            base=sum(plane(j,v) for j,v in enumerate(d))+sum(line(i,Q) for i in range(7))
            scale=12000
            slope=[]
            for j,u in enumerate(upper):
                v=(plane(j,d[j]+u)-plane(j,d[j]))/u if u else F(0)
                if Q:v+=sum((line(i,0)-line(i,Q))/Q for i in J[j])
                slope.append(-((-v*scale)//1))
            cost=np.array(slope+[0]*7,dtype=np.int64)
            if np.any((cost>0)&(up>0)):
                res=linprog(-cost,A_ub=A,b_ub=rhs,bounds=list(zip(np.zeros(n+7),up)),method="highs")
                assert res.success
                lam=np.maximum(0,np.rint(-res.ineqlin.marginals*100)).astype(np.int64)
                excess=np.maximum(0,100*cost-lam@A)
                bound=base+F(int(lam@rhs+excess@up),100*scale)
            else:bound=base
            if s not in worst or bound>worst[s][0]:worst[s]=bound,b
            if s==-1:
                key=(max(b),b.count(max(b)))
                typ[key]=max(typ[key],bound)
    return count,worst,typ
for m in (4,5,6):
    out=[star(p,m) for p in (1,2)]
    print("m",m,"point orbits 1 & 2, star profile counts",[r[0] for r in out],flush=True)
    for s in (-1,0,1):
        bounds=[r[1][s][0] for r in out]
        glob=4*sum(bounds) if s<0 else (13+8*s)*max(bounds)
        print(" allocation",s,"local max",list(map(str,bounds)),"loss <=",str(glob),
              "P >=",220-(glob//1),"worst stars",[r[1][s][1] for r in out],flush=True)
    print("unweighted upper loss by (largest line,multiplicity), point 1:",
          [(k,str(v)) for k,v in sorted(out[0][2].items())],flush=True)
```
