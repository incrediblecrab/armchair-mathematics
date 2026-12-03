```python
import itertools, math
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

# Each line: fair arity; maximal biased degree by fair degree (-1 omitted);
# numbers of biased directions with reversed derivative sign.
groups = """
1 53 0
1 22 12
1 32 23
2 221 01
2 22- 1
2 65- 1
2 220 1
2 321 123
2 222 12
2 32- 3
2 320 3
3 2110 01
3 2111 0
3 2211 01
3 221- 1
3 321- 12
3 222- 1
3 2210 1
3 3210 12
3 2220 1
3 2221 1
3 2222 1
4 221-- 0
4 321-- 02
4 2110- 0
4 2210- 012
4 3210- 012
4 21100 01
5 21100- 0
5 211000 0
5 2210-- 1
5 3210-- 1
6 2210--- 1
7 1000---- 0
7 1100---- 0
7 1110---- 0
7 1111---- 0
8 0000----- 0
"""
def safe(A,B,M):
    U,V=A*A,F(3,4)*B*B
    if not B: return U<=max(a for a,b in M)
    if not A: return V<=max(b for a,b in M)
    pts=[(F(1,max(a for a,b in M)),0),(0,F(1,max(b for a,b in M)))]
    for i,(a,b) in enumerate(M):
        if a*b:
            R=U/a+V/b
            if R>1 and all(c*U/a**2+d*V/b**2<=R for c,d in M):
                return False
        for c,d in M[:i]:
            det=a*d-b*c
            if det: pts.append((F(d-b,det),F(a-c,det)))
    for x,y in pts:
        if min(x,y)<0 or any(a*x+b*y>1 for a,b in M): continue
        z=1-U*x-V*y
        if z<0 or z*z<4*U*V*x*y: return False
    return True

def run(u,I,j):
    m=8-u; ns=u,m-j,j
    pts=list(itertools.product(*(range(s+1) for s in ns)))
    M=[(a,b) for a,b in enumerate(I) if b>=0 and (a==u or b>I[a+1])]
    K=2**max((a+2*b-1 for a,b in M if a),default=0)
    L=2**max((a+2*b-2 for a,b in M if b),default=0)
    den=2**(u+2*m); mass=den//2
    tests=[]
    for h in range(math.isqrt(u*K*K)+1):
        A=F(h,K)
        lo,hi=-1,math.isqrt(4*m*L*L//3)+1
        last=hi
        while hi-lo>1:
            t=(lo+hi)//2
            if safe(A,F(t,L),M): lo=t
            else: hi=t
        if hi==last: continue
        B=F(hi,L)
        if A*A/u+(3*B*B/(4*m) if m else 0)>1: continue
        if not tests or tests[-1][1]!=B: tests.append((A,B))
    nx=len(pts)
    cap=[math.prod(math.comb(s,i) for s,i in zip(ns,p)) for p in pts]
    w=[3**(m-b-c) for a,b,c in pts]
    eq=[w+[0]*m]; rhs=[mass]
    for p in pts:
        if p[1]+p[2]<=I[p[0]]: continue
        eq.append([(-1)**(sum(p)-sum(q))*math.prod(math.comb(s-l,i-l)
                   for s,i,l in zip(ns,p,q)) if all(l<=i for l,i in zip(q,p))
                   else 0 for q in pts]+[0]*m)
        rhs.append(0)
    # Ternary carry after the top d biased layers is an integer. Include it
    # explicitly so a split on that coordinate prunes entire residue classes.
    for d in range(1,m+1):
        z=[v if b+c>m-d else 0 for (_,b,c),v in zip(pts,w)]
        step=3**d; rem=mass%step
        lim=min(mass,sum(a*b for a,b in zip(cap,z)))
        if lim<rem: return 0,len(tests),[],0
        cap.append((lim-rem)//step)
        y=[0]*m; y[d-1]=-step
        eq.append(z+y); rhs.append(rem)
    g0=[z*(4*a-2*u) for (a,b,c),z in zip(pts,w)]+[0]*m
    g1=[z*(16*(b-c)-4*(m-2*j)) for (a,b,c),z in zip(pts,w)]+[0]*m
    C=np.array(eq+[[-a for a in row] for row in eq]+[[-a for a in g0],[-a for a in g1]],dtype=np.int64)
    R=np.maximum(1,abs(C).max(axis=1)); mat=np.column_stack((C/R[:,None],-np.ones(len(C))))
    cap=np.array(cap,dtype=np.int64); zero=np.zeros_like(cap)
    Cobj=C.astype(object); cvec=np.r_[np.zeros(len(cap)),1.]
    cuts=[]; bad=[]; nodes=0
    for A,B in tests:
        a,b=math.ceil(A*den),math.ceil(B*3*den)
        if any(s+h*a+l*b>0 for s,h,l in cuts): continue
        d=np.array(rhs+[-t for t in rhs]+[-a,-b]); dobj=d.astype(object)
        def check(low,up,depth):
            nonlocal nodes
            if nodes>=1800 or nodes-start>=301: return "budget"
            nodes+=1
            q=linprog(cvec,A_ub=mat,b_ub=d/R,bounds=list(zip(low,up))+[(0,None)],method="highs")
            if not q.success: return "LP"
            y=np.rint(np.maximum(0,-q.ineqlin.marginals)/R*2**33).astype(np.int64).astype(object)
            z=y@Cobj
            val=sum(min(c*a,c*b) for c,a,b in zip(z,low.tolist(),up.tolist()))-y@dobj
            if val>0:
                if not depth: cuts.append((val-y[-2]*a-y[-1]*b,y[-2],y[-1]))
                return None
            x=q.x[:-1]; v=np.rint(x).astype(np.int64)
            if np.all(C@v<=d) and np.all(low<=v) and np.all(v<=up): return "layers"
            fr=abs(v-x); fr[low==up]=-1
            fr[nx:]*=1.5
            i=int(fr.argmax())
            if fr[i]<1e-8: return "no cut"
            cut=math.floor(x[i])
            if not low[i]<=cut<up[i]: return "split"
            rr=up.copy(); rr[i]=cut
            ll=low.copy(); ll[i]=cut+1
            return check(low,rr,depth+1) or check(ll,up,depth+1)
        start=nodes
        res=check(zero,cap,0)
        if res: bad.append((A,B,res))
    return nodes,len(tests),bad,len(cuts)

total=Counter()
for line in groups.strip().splitlines():
    u,code,js=line.split(); I=tuple(-1 if c=="-" else int(c) for c in code)
    for j in js:
        n,t,bad,h=run(int(u),I,int(j))
        total.update(nodes=n,tests=t,left=len(bad),contexts=1,unresolved=int(bool(bad)))
        print(u,code,j,"tests",t,"nodes",n,"left",len(bad),bad[:4],flush=True)
print(dict(total))
```
