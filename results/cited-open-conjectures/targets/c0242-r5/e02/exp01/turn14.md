```python
from math import comb, gcd
from itertools import product
from time import monotonic
from collections import Counter

# Use both possible endpoint configurations, with no reflection symmetry
# assumption on F. Each gives a two-coordinate projection of the SAME
# child moment lattice and a first *deviation* with values in {1,2}.
def projected(n, unequal):
    e = (n & 1) ^ unequal
    last = (n-1)//2 if unequal else n//2
    V = []
    c = 1
    for j in range(last+1):
        z = n-2*j
        x = (-c if j&1 else c) * z**e
        V.append((x, x*z*z, 1 if 2*j==n else 2))
        c = c*(n-j)//(j+1)
    # Equal endpoints: complement to zero, variable F(j)+F(n-j).
    # Unequal endpoints: reflect to F(0)=1, variable 1-F(j)+F(n-j).
    # The unpaired even midpoint does not contribute to unequal's odd tests.
    target = (sum(x for x,y,d in V), sum(y for x,y,d in V)) if unequal else (0,0)
    return V,target

def prepare(V):
    # The suffix lattice is g * span((1,T),(0,U)); U=0 means rank one.
    rows = [None]*(len(V)+1)
    g=T=U=0
    lx=ly=hx=hy=0
    rows[-1]=(g,T,U,lx,hx,ly,hy)
    for i in reversed(range(len(V))):
        x,y,m=V[i]
        lx+=min(0,m*x); hx+=max(0,m*x)
        ly+=min(0,m*y); hy+=max(0,m*y)
        if not g:
            g=abs(x); T=y//x; U=0
        else:
            ng=gcd(g,x)
            f,x0,y0=g//ng,x//ng,y//ng
            b=pow(x0,-1,f) if f>1 else 0
            aa=(1-b*x0)//f
            U=gcd(f*U,f*(y0-x0*T))
            T=aa*f*T+b*y0
            if U: T%=U
            g=ng
        rows[i]=(g,T,U,lx,hx,ly,hy)
    return rows

def allowed(x,y,row):
    g,T,U,lx,hx,ly,hy=row
    if not (lx<=x<=hx and ly<=y<=hy): return False
    if not g: return x==y==0
    if x%g or y%g: return False
    z=y//g-T*(x//g)
    return not (z%U if U else z)

def root(V,H,target,a,cap):
    if not allowed(*target,H[a]):
        return "dead"
    cur={target}
    for i in range(a,len(V)):
        v,w,m=V[i]
        nxt=set()
        for x,y in cur:
            for d in range(int(i==a),m+1):
                xx,yy=x-d*v,y-d*w
                if xx==yy==0:
                    return "projected_match"
                if allowed(xx,yy,H[i+1]):
                    nxt.add((xx,yy))
                    if len(nxt)>cap: return "cut"
        if not nxt: return "dead"
        cur=nxt
    raise AssertionError

def init(n,unequal,cap):
    V,t=projected(n,unequal)
    H=prepare(V)
    pending=set()
    stats=Counter()
    for a in range(1,len(V)):
        status=root(V,H,t,a,cap)
        stats[status]+=1
        if status!="dead": pending.add(a)
    if unequal: assert t!=(0,0)
    return pending,stats

# Independent oracle enumerates actual child bits. It tests the particular
# moment projection, NOT all four moments, so positive tests are possible.
checks=pos=neg=0
for n in range(5,15):
    for unequal in (0,1):
        truth=set()
        e=(n&1)^unequal
        weights=[tuple((-1)**(j&1)*comb(n,j)*(n-2*j)**h for j in range(n+1))
                 for h in (e,e+2)]
        for inner in product((0,1),repeat=n-1):
            F=(unequal,)+inner+(0,)
            if any(sum(x*y for x,y in zip(row,F)) for row in weights): continue
            stop=(n-1)//2 if unequal else n//2
            for j in range(1,stop+1):
                v=1-F[j]+F[n-j] if unequal else F[j]+F[n-j]
                if v: truth.add(j);break
        got,stats=init(n,unequal,2**n)
        assert not stats["cut"] and truth==got,(n,unequal,truth,got)
        checks+=1;pos+=len(got);neg+=stats["dead"]
print("actual_child_projection_oracles",checks,"positive_root_decisions",pos,
      "negative",neg,flush=True)

deadline=monotonic()+225
for n in (8193,8194,8195,8196,8197,8198,8199,8200,8201,8202,8203,8204):
    if monotonic()>deadline-10: break
    for unequal in (0,1):
        tic=monotonic()
        pending,stats=init(n,unequal,12)
        print("n",n,"unequal_endpoints",unequal,"root_exhaustions",stats["dead"],
              "width_cutoffs",stats["cut"],"full_projected_matches",stats["projected_match"],
              "unresolved",len(pending),"deepest",max(pending,default=-1),
              "seconds",round(monotonic()-tic,2),flush=True)
```
