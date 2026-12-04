```python
from itertools import combinations
from functools import reduce
from itertools import accumulate
import numpy as np

P = [(i,j) for i in range(9) for j in range(9-i)]
ix = {p:k for k,p in enumerate(P)}
sites = [(2,2),(3,2),(2,3),(3,3)]
steps = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
adj = {p:{(p[0]+a,p[1]+b) for a,b in steps} & ix.keys() for p in P}
rh = []
for p,q in combinations(P,2):
    if q in adj[p] and len(opp:=adj[p]&adj[q])==2:
        rh.append(tuple(ix[s] for s in (p,q,*sorted(opp))))
R = np.zeros((len(rh),45),dtype=int)
for k,(i,j,l,n) in enumerate(rh):
    R[k,[i,j]]=1
    R[k,[l,n]]=-1
K=np.unique(R[:,[ix[t] for t in sites]],axis=0)
assert R.shape==(84,45) and len(K)==22

# u=h2-h1=(a,b,c,d), with a<=-1, b>=1. For each case,
# feasible u are base + arbitrary nonnegative integer combinations of rays.
# A move from vertex 1 must have k*u<=-1 on each damaged row;
# from vertex 2 it suffices to have k*u>=1 there.
D0=np.diag([-1,1,-1,-1])
D1=np.diag([-1,1,-1,1])
D2=np.array([[-1,0,0,1],[0,1,0,1],[0,0,1,1],[0,0,0,-1]])
D3=D2.copy(); D3[3,3]=1
cases=[
    ("c<=0,d<=0",1,[0,1,0,0],[-1,1,0,0],D0),
    ("c<=0,d>=1",1,[0,1,0,1],[-1,1,0,1],D1),
    ("c>=1,d<b+c-a",2,[1,0,0,0],[-1,1,1,2],D2),
    ("c>=1,d>=b+c-a",2,[0,0,0,-1],[-1,1,1,3],D3)]
for name,vertex,move,base,rays in cases:
    loss=K@move
    assert min(loss)==-1
    rows=K[loss<0]
    sign=-1 if vertex==1 else 1
    intercept=sign*(rows@base); slopes=sign*(rows@rays.T)
    assert min(intercept)>=1 and np.all(slopes>=0)
    print(name,"from",vertex,"move",move,"damaged normals",rows.tolist(),
          "min reserve and min ray slope",int(min(intercept)),int(slopes.min()))

# Independent full-fiber count by integer rhombus propagation, not LR words.
def hives(parts,m):
    lam,mu,nu=[tuple(m*x for x in part)+(0,)*(8-len(part)) for part in parts]
    la,mb,nu=[tuple(accumulate(part,initial=0)) for part in (lam,mu,nu)]
    assert la[-1]+mb[-1]==nu[-1]
    lo=[]; hi=[]
    for i,j in P:
        # Horizontal increments at height j are <= corresponding increments
        # at height zero, by the (1,0),(0,1) rhombi. Sum from either end.
        l=la[-1]+mb[j]-(la[8-j]-la[i])
        h=nu[j]+la[i]
        if i==0: l=h=nu[j]
        elif j==0: l=h=la[i]
        elif i+j==8: l=h=la[-1]+mb[j]
        lo.append(l); hi.append(h)
    def search(lo,hi):
        while True:
            changed=False
            for i,j,k,l in rh:
                cap=hi[i]+hi[j]-lo[k]-lo[l]
                if cap<0: return
                for a in (i,j):
                    v=hi[a]-cap
                    if v>lo[a]:
                        lo[a]=v; changed=True
                for a in (k,l):
                    v=lo[a]+cap
                    if v<hi[a]:
                        hi[a]=v; changed=True
            if any(a>b for a,b in zip(lo,hi)): return
            if not changed: break
        w=[(b-a,i) for i,(a,b) in enumerate(zip(lo,hi)) if b>a]
        if not w:
            assert min(R@lo)>=0
            yield tuple(lo)
            return
        _,i=min(w)
        for v in range(lo[i],hi[i]+1):
            l=lo.copy(); h=hi.copy()
            l[i]=h[i]=v
            yield from search(l,h)
    return list(search(lo,hi))

u=(-1,1,0,0)
data=[
    (2,1,((4,4,3,2,1),(4,4,3,2),(6,6,5,4,4,2)),(-1,0,-1,0),(0,1,1,0),(7,26)),
    (2,-1,((4,4,3,2),(5,4,2,1),(6,6,4,4,3,2)),(-1,0,0,0),(-2,0,-2,0),(10,50)),
    (3,1,((4,4,3,1),(6,4,3,2),(6,6,5,4,4,2)),(-1,0,-1,0),(0,1,1,0),(5,30)),
    (3,-1,((4,4,3,1),(6,4,2,1),(6,6,4,4,3,2)),(-1,0,0,0),(-3,0,-3,0),(5,30))]
def lift(x):
    y=np.zeros(45,int); y[[ix[t] for t in sites]]=x
    return y
for m,sg,b,v,w,expected in data:
    base=set(hives(b,1)); stretched=set(hives(b,m))
    assert (len(base),len(stretched))==expected
    anchors=[np.array(h) for h in base
             if tuple(h+lift(u)) in base and tuple(h+lift(v)) in base
             and tuple(m*np.array(h)+lift(w)) in stretched]
    assert anchors and all(sg*((w[2]-w[3])-m*(a[2]-a[3]))>=1 for a in ([0]*4,u,v))
    print("full hive counts",m,sg,expected,"matching joint anchors",len(anchors),flush=True)
    if m==3 and sg==1:
        h=anchors[0]
        print("all five base offsets relative to matching h1 (unlisted entries zero):",
              sorted([[(P[i],int(d)) for i,d in enumerate(x-h) if d] for x in base]))
```
