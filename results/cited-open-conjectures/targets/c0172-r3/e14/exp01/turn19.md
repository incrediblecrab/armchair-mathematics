```python
from functools import cache
from itertools import combinations
from math import factorial
from collections import Counter
from pysat.solvers import Solver

def edge(i,j):
    if i>j:i,j=j,i
    assert i<j
    return 1<<(j*(j-1)//2+i)

@cache
def relabel_table(vertices):
    return tuple(edge(vertices[i],vertices[j])
                 for j in range(len(vertices)) for i in range(j))

def relabel(z,vertices):
    t=relabel_table(vertices)
    w=0
    while z:
        b=z&-z
        w|=t[b.bit_length()-1]
        z-=b
    return w

@cache
def disks(k,h):
    # Independent generator: remove the triangle at the oriented boundary
    # edge (k-1,0). Interior vertices get canonical first-encounter labels.
    if k==2:return (edge(0,1),) if h==0 else ()
    root=edge(0,k-1)
    out=[]
    for p in range(1,k-1):
        for j in range(h+1):
            A=disks(p+1,j)
            B=disks(k-p,h-j)
            if not A or not B:continue
            av=tuple(range(p+1))+tuple(range(k,k+j))
            bv=tuple(range(p,k))+tuple(range(k+j,k+h))
            rr=[relabel(b,bv)|root for b in B]
            for a in A:
                l=relabel(a,av)
                out.extend(l|r for r in rr)
    if h:
        # The third vertex is interior. A pre-existing root chord in the
        # exposed (k+1)-gon would create a duplicate edge on restoration.
        out.extend(z|root for z in disks(k+1,h-1) if not z&root)
    fac=factorial
    num=2*fac(2*k-3)*fac(4*h+2*k-5)
    den=fac(k-1)*fac(k-3)*fac(h)*fac(3*h+2*k-3)
    assert len(out)==len(set(out)) and len(out)*den==num,(k,h,len(out))
    return tuple(out)

def cells(c,z):
    for i in range(len(c)):
        for j in range(i+2,len(c)):
            if (i,j)==(0,len(c)-1) or not z&edge(c[i],c[j]):continue
            return cells(c[i:j+1],z)+cells(c[j:]+c[:i+1],z)
    return [c]

def verify_geometry(z,k,h):
    N=[set() for _ in range(k+h)]
    for i,j in combinations(range(k+h),2):
        if z&edge(i,j):N[i].add(j);N[j].add(i)
    inside=set(range(k,k+h))
    if any(len(N[v]&inside)>1 for v in inside):return
    pairs=[(v,w) for v in sorted(inside) for w in N[v]&inside if v<w]
    if not pairs:return
    parts=pairs+[(v,) for v in sorted(inside) if not N[v]&inside]
    polygons=cells(tuple(range(k)),z)
    used=set()
    counts=Counter()
    for part in parts:
        U=set.union(*(N[v]-inside for v in part))
        fits=[c for c in polygons if U<=set(c)]
        assert len(fits)==1 and set(fits[0])==U
        c=fits[0]
        assert c not in used
        used.add(c)
        if len(part)==1:continue
        X,Y=(N[v]-inside for v in part)
        common=X&Y
        assert len(common)==2
        for start in range(len(c)):
            cc=c[start:]+c[:start]
            p,q=sorted(cc.index(v) for v in common)
            A=set(cc[p:q+1]); B=set(cc[q:]+cc[:p+1])
            assert (X,Y)==(A,B) or (X,Y)==(B,A)
            if (p,q)==(0,len(cc)-1):
                assert z&edge(cc[p],cc[q])
                counts["real-common-edge parent"]+=1
            else:
                t=next(i for i in (p,q) if 0<i<len(cc)-1)
                L,R=(B,A) if t==p else (A,B)
                assert {cc[t-1],cc[t]}<=L and {cc[t],cc[t+1]}<=R
                counts["internal common corner"]+=1
            if (q-p not in (1,len(cc)-1)):
                assert not z&edge(cc[p],cc[q])
                counts["virtual chord absent"]+=1
    assert all(len(c)==3 for c in polygons if c not in used)
    return N,len(pairs),counts

def finish(N,k):
    n=len(N)
    runs=[1+(i%3==0)+(len(N[i])%3==0) for i in range(k)]
    m=sum(runs)
    N.extend(set() for _ in range(m))
    def add(i,j):
        N[i].add(j);N[j].add(i)
    for i in range(m):add(n+i,n+(i+1)%m)
    pos=0
    for v,l in enumerate(runs):
        for i in range(l+1):add(v,n+(pos+i)%m)
        pos+=l
    assert sum(map(len,N))==2*(3*len(N)-3-m)
    tri=sum(len(N[i]&N[j]) for i,U in enumerate(N) for j in U if i<j)//3
    return tri==2*len(N)-2-m

def certify(N):
    var=lambda v,c:4*v+c+1
    C=[]
    for v,U in enumerate(N):
        C.append([var(v,c) for c in range(4)])
        C.extend([-var(v,i),-var(v,j)] for i,j in combinations(range(4),2))
        for bad in combinations(range(4),min(3,len(U))-1):
            C.append([var(w,c) for w in U for c in range(4) if c not in bad])
    with Solver(name='g4',bootstrap_with=C) as s:
        if not s.solve():return False
        m=set(s.get_model())
    f=[next(c for c in range(4) if var(v,c) in m) for v in range(len(N))]
    assert sum(max(0,min(3,len(U))-len({f[w] for w in U})) for U in N)==0
    return True

totals=Counter();joins=Counter();pairs=Counter();orders=Counter()
for h,upper in [(2,8),(3,7),(4,6)]:
    for k in range(4,upper+1):
        stats=Counter()
        for z in disks(k,h):
            stats["rooted cores"]+=1
            ans=verify_geometry(z,k,h)
            if ans is None:continue
            N,size,t=ans
            joins.update(t); pairs[size]+=1
            facial=finish(N,k)
            if not certify(N):
                print("UNRESTRICTED FAILURE: boundary",k,"hidden",h,"core edge mask",z,
                      "full adjacency",list(map(sorted,N)),flush=True)
                raise SystemExit
            stats["verified"]+=1;stats["no separating triangles"]+=facial
            orders[len(N)]+=1
        totals.update(stats)
        print("perimeter,hidden",k,h,dict(stats),flush=True)
print("totals",dict(totals),"orders",(min(orders),max(orders)),"by matching size",dict(pairs))
print("root placements on paired cells",dict(joins))
```
