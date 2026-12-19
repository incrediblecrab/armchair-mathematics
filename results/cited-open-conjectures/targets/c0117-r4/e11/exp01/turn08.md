```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, prod

# Does the latest possible first hit minimize the marked (theta,phi)=(0,1)
# boundary contribution PER marked pair? This would reduce s-k+1 sign
# tests to one. Test the two terms in that comparison separately as well.
small = 32
stress = [(100,2),(300,2),(600,2),(90,3),(160,3),(240,3),
          (65,4),(92,4),(115,4),(52,5),(65,5),(48,6)]
F = [factorial(i) for i in range(max(s for s,k in stress)+small+3)]

def shapes(n,k,cap=None):
    if cap is None:
        cap = n
    if k==1:
        if 1<=n<=cap:
            yield (n,)
        return
    for a in range((n+k-1)//k,min(cap,n-k+1)+1):
        for p in shapes(n-a,k-1,a):
            yield (a,)+p

# Partitions are stored as lists of COLUMN heights. A width increase
# appends a 1. The hook formula below is invariant under transposition.
@lru_cache(maxsize=70000)
def dim(p):
    z = [a+len(p)-1-i for i,a in enumerate(p)]
    return (F[sum(p)]*prod(a-b for i,a in enumerate(z) for b in z[i+1:])
            //prod(F[a] for a in z))

counts = defaultdict(Counter)
first = {}
stress_results = []
def record(label,x,key,detail):
    counts[label][(x>0)-(x<0)] += 1
    if x<0 and label not in first:
        first[label] = (key,detail)

def run(s,k):
    lower = list(shapes(s,k-1))
    L = q = Y = 0
    for p in lower:
        f=dim(p)
        y=dim(p+(1,))-f
        L+=f*f
        q+=f*y
        Y+=y*y

    # Start with v, yplus and A*Bw at size s. Propagating these three
    # covectors down by A* evaluates their inner products with every
    # first-hit cohort, without storing each cohort or enumerating paths.
    adj={}
    H=g=qcheck=0
    for p in shapes(s,k):
        f=dim(p)
        gp=dim(p+(1,))-f
        cp=s*dim(p[:-1])-f if p[-1]==1 else 0
        adj[p]=(f,gp,cp)
        H+=f*f
        g+=f*gp
        qcheck+=f*cp
    assert qcheck==q
    B=H*((s+1)*L-Y)+g*(L+2*q)-(L+q)*q

    data={}
    for r in range(s,k-1,-1):
        h=u=v=0
        prev={}
        for p,(x,y,z) in adj.items():
            if p[-1]==1:
                f=dim(p[:-1])
                h+=f*x
                u+=f*y
                v+=f*z
            if r>k:
                for i,a in enumerate(p):
                    if a>1 and (i+1==k or a>p[i+1]):
                        parent=p[:i]+(a-1,)+p[i+1:]
                        old=prev.get(parent)
                        prev[parent]=(old[0]+x,old[1]+y,old[2]+z) if old else (x,y,z)
        assert h>0
        data[r]=(h,u,v,h*((s+1)*L-Y)+u*(L+2*q)-v*(L+q))
        adj=prev
    assert tuple(map(sum,zip(*data.values())))==(H,g,q,B)
    hs,us,vs,zs=data[s]
    for r in range(k,s+1):
        h,u,v,z=data[r]
        key=(s,k,r)
        record("marked group nonnegative",z,key,data[r])
        if r<s:
            hn,un,vn,zn=data[r+1]
            detail=(data[r],data[r+1])
            record("g_r/H_r decreases",u*hn-un*h,key,detail)
            record("q_r/H_r increases",vn*h-v*hn,key,detail)
            record("group/H_r decreases",z*hn-zn*h,key,detail)
            record("latest hit minimizes group/H_r",z*hs-zs*h,key,(data[r],data[s]))
    if (s,k) in stress:
        bad=[r for r,(h,u,v,z) in data.items() if z*hs<zs*h]
        stress_results.append(((s,k),len(bad),1000000*zs//(hs*L)))

for s in range(2,small+1):
    for k in range(2,s+1):
        run(s,k)
for s,k in stress:
    run(s,k)
print("All 2<=k<=s<=32 plus the isolated stress pairs below.")
for label,c in counts.items():
    print(label, "(negative,zero,positive)",tuple(c[i] for i in (-1,0,1)),
          "first negative (s,k,r),(H_r,g_r,q_r,z_r) data:",first.get(label))
print("Stress: (s,k), number below latest normalized group,"
      " floor(10^6 * z_s/(H_s(marked)*L))")
for line in stress_results:
    print(*line)
```
