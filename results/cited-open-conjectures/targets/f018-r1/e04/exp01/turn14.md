```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from time import monotonic
import sympy as sp

# Complete the unbounded minimal-nonsplit enumeration for both arm shapes
# (1,1,4) and (1,2,3), separately for every compatible target system.
# Choose signs +,+,- on the three outward arms. The only equal-sign
# columns join the unique node u of the first arm to the second arm.
# Split u into u and u': attach the exceptional columns to u' and negate
# their incidence there. All columns are now ordinary directed links.
#
# On the actual deficient component C, the transformed demands are fixed:
# k=sum_C w, b[u']= -k, b[u]=2w[u]-k, other b[i]=2w[i].
# k must be odd. The projected and lifted zero kernels coincide on C:
# summing the original zero equations forces net exceptional flow zero.
# Thus minimality is exactly acyclicity of each ordinary directed flow.
# This gives finite exact enumeration without a segment-degree cutoff.

@cache
def tris(a,b):
    if b-a<=2:return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((s*a+k)%N,(s*b+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b

def geometry(T):
    n=len(T);N=n+3;B=sp.zeros(n);nodes=[]
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in bd or x in T for x in F):continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    br=[i for i,f in enumerate(nodes) if len(f)==3]
    if len(br)!=1:return
    root=br[0];arms=[]
    for e in nodes[root]:
        u=root;seq=[]
        while True:
            v=next(i for i,nd in enumerate(nodes) if e in nd and i!=u)
            seq.append((e,v))
            nxt=[i for i in nodes[v] if i!=e]
            if not nxt:break
            u,e=v,nxt[0]
        arms.append(tuple(seq))
    arms.sort(key=lambda seq:(len(seq),seq))
    shape=tuple(map(len,arms))
    if shape[0]!=1:return
    A=[];p=[];armno=[]
    for t,arm in enumerate(arms):
        s=1 if t<2 else -1
        mask=0
        for e,v in arm:
            mask|=1<<e;p.append(mask);armno.append(t)
            A.append(tuple((s if i==e else -s) if i in nodes[v] else 0 for i in range(n)))
    p.append(0);armno.append(-1)
    A=sp.Matrix(A);assert abs(A.det())==1
    W=A*B.inv()
    def normalized(w):
        return min(w,tuple(-a for a in w))
    ws=tuple(normalized(tuple(map(int,W[:,j]))) for j in range(n))
    pairs=list(combinations(range(n+1),2));pm=[p[i]^p[j] for i,j in pairs]
    for (i,j),m in zip(pairs,pm):
        f=tuple(map(int,A*sp.Matrix([(m>>a)&1 for a in range(n)])))
        ends=tuple(q for q in range(n) if f[q])
        assert ends==tuple(q for q in (i,j) if q!=n)
        if j!=n:assert (f[i]==f[j])==(i==0 and armno[j]==1)
    U=tris(0,N-1)
    path={x:sum(1<<j for j,y in enumerate(T) if cross(x,y)) for t in U for x in t}
    seg={x:sum(1<<a for a,m in enumerate(pm) if path[x]&m==m) for x in path}
    systems=Counter()
    for t in U:
        h=0
        for x in t:h|=seg[x]
        # Only systems using a turn between every pair of arms can fail.
        used={(armno[i],armno[j]) for z,(i,j) in enumerate(pairs)
              if h>>z&1 and j!=n and armno[i]!=armno[j]}
        if len(used)==3:systems[h]+=1
    assert (1<<len(pm))-1 in systems
    return shape,ws,systems

@cache
def positions(mask):
    return tuple(i for i in range(mask.bit_length()) if mask>>i&1)
@cache
def allocations(d,targets):
    if not d:return ((0,()),)
    if not targets:return ()
    i=targets&-targets
    j=i.bit_length()-1
    return tuple((mask|(i if a else 0),(((j,a),) if a else ())+rest)
                 for a in range(d+1)
                 for mask,rest in allocations(d-a,targets^i))

def addto(out,p,shift=0,mult=1):
    if not p:return
    size=shift+len(p)
    if len(out)<size:out.extend([0]*(size-len(out)))
    for i,c in enumerate(p):
        if c:out[shift+i]+=mult*c
def addprod(out,p,q,sgn=1):
    if len(p)>len(q):p,q=q,p
    for i,a in enumerate(p):
        if a:addto(out,q,i,sgn*a)
def trim(p):
    while p and not p[-1]:p.pop()
    return tuple(p)

def solve_system(shape,h,ws):
    n=sum(shape);root=n;aux=n+1;N=n+2;whole=(1<<n)-1
    adj=[0]*N
    for z,(i,j) in enumerate(combinations(range(n+1),2)):
        if not h>>z&1:continue
        if i==0 and 1<=j<=shape[1]:i=aux
        adj[i]|=1<<j;adj[j]|=1<<i

    # Count by total edge multiplicity. The smallest currently available
    # source uniquely orders each DAG. A skipped smaller vertex must
    # acquire a predecessor before it can itself be chosen.
    @cache
    def dag(active,b,need):
        if not any(b):return () if need else (1,)
        out=[]
        for i in positions(active&~need):
            d=b[i]
            if d<0:continue
            rem=active^(1<<i);dest=adj[i]&rem
            if d and not dest:continue
            obligations=need|(rem&((1<<i)-1))
            for pred,ks in allocations(d,dest):
                left=obligations&~pred
                if any(not adj[y]&rem for y in positions(left)):continue
                nb=list(b);nb[i]=0
                for j,k in ks:nb[j]+=k
                addto(out,dag(rem,tuple(nb),left),d)
        return trim(out)
    def flow(mask,b):
        if sum(b[i] for i in positions(mask)):return ()
        return dag(mask,tuple(x if mask>>i&1 else 0 for i,x in enumerate(b)),0)

    result={}
    for w in sorted(set(ws)):
        b=tuple(2*a for a in w)+(0,0)
        conn={};total=[]
        for C in range(1,1<<n,2):
            k=sum(w[i] for i in positions(C))
            if not k%2:continue
            # A deficient connected component must touch all three arms.
            if not (C&((1<<(1+shape[1]))-2) and C>>(1+shape[1])):continue
            bc=list(b);bc[0]-=k;bc[aux]=-k
            a=list(flow(C|(1<<aux),bc))
            if not a:continue
            # Remove disconnected solutions by their actual u-component.
            # Any other component consists entirely of ordinary edges and
            # consequently has sum of original demands zero.
            for D,z in conn.items():
                if D&C==D:addprod(a,z,flow(C^D,b),-1)
            assert all(x>=0 for x in a)
            z=trim(a)
            if not z:continue
            conn[C]=z
            O=(whole^C)|(1<<root)
            bo=list(b);bo[root]=-sum(bo[i] for i in positions(O))
            addprod(total,z,flow(O,bo))
        result[w]=trim(total)
    dag.cache_clear()
    return result

start=monotonic()
for n in (4,6):
    N=n+3;data={}
    groups=defaultdict(set)
    for T in sorted(t for t in tris(0,N-1) if t==canon(t,N)):
        z=geometry(T)
        if z:
            shape,ws,systems=z;data[T]=z
            for h in systems:groups[shape,h].update(ws)
    print("A",n,"initial orbits",len(data),"distinct (shape, target system)",len(groups),flush=True)
    # First obtain the unrestricted counts for all these initial seeds.
    polys={}
    mx=(1<<(n*(n+1)//2))-1
    keys=sorted(groups,key=lambda q:(q[1]!=mx,q[0],-q[1].bit_count(),q[1]))
    for shape,h in keys:
        polys[shape,h]=solve_system(shape,h,groups[shape,h])
        if h==mx:
            print("full-system counts: shape",shape,"(normalized direction, number, maximal degree)",
                  [(w,sum(a),len(a)-1) for w,a in sorted(polys[shape,h].items())],
                  "seconds",round(monotonic()-start,1),flush=True)
    grand=Counter()
    for T,(shape,ws,systems) in data.items():
        union=[polys[shape,mx][w] for w in ws]
        bydir=[sum(a) for a in union]
        hosts=[sum(count for h,count in systems.items() if polys[shape,h][w]) for w in ws]
        perhost=sum(count*sum(polys[shape,h][w]) for h,count in systems.items() for w in ws)
        bydeg=Counter()
        for a in union:bydeg.update({d:c for d,c in enumerate(a) if c})
        if n==4:assert bydir==[6,2,10,10] and hosts==[4,3,3,3]
        if n==6:
            assert [bydeg[d] for d in range(3,9)]==(
                [1,6,33,128,464,1210] if shape==(1,1,4) else [0,3,40,187,661,1508])
            if T==((0,2),(0,3),(0,4),(0,5),(0,7),(5,7)):
                assert bydir==[2409,140,277,700,5456,5456]
        grand.update(bydeg)
        print("T",T,"all degrees: distinct minimal nonsplits by direction",bydir,
              "obstructed targets by direction",hosts,"sum with target multiplicity",perhost,
              "largest degree",max(bydeg),flush=True)
    print("A",n,"complete minimal nonsplits for these arm shapes:",sum(grand.values()),
          "degree distribution",sorted(grand.items()),"seconds",round(monotonic()-start,1),flush=True)
```
