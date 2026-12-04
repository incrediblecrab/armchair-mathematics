```python
from math import comb
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx

# Cover the entire integer quadrant p,q >= 2 for a fixed (s,r,k).
# On a translated cone, expand each count in the nonnegative basis
# C(U,h)C(V,l). A single product must dominate the splice in EVERY
# coefficient. If none does, subdivide the cone, not the family.
@lru_cache(maxsize=100000)
def L(n,h):
    return sum(comb(n,j) for j in range(min(n,h)+1))

@lru_cache(maxsize=30000)
def products(p,q,m):
    return tuple(2*L(p+2*u,u)*L(q+2*(m-u),m-u) for u in range(m+1))

def plus(a,b,t=1):
    return (a[0]+t*b[0],a[1]+t*b[1])

def diffcol(rows):
    out=[]
    while rows:
        out.append(rows[0])
        rows=[tuple(b-a for a,b in zip(u,v)) for u,v in zip(rows,rows[1:])]
    return out

class Budget(Exception):
    pass

def cover(m,s,k,deadline):
    r,d=m-s,2*k-1
    A=[(i,j,e) for i in range(min(s,d)+1) for e in (0,1)
       for j in range(r+1,r-k+i+e+1)]
    O=[(i,j,e) for i in range(min(s,d)+1) for e in (0,1)
       for j in range(max(0,r-k+i+e+1),r+1)]
    profiles=A+O
    na=len(A)
    stats=Counter()
    unresolved=[]
    def clock():
        if monotonic()>deadline:
            raise Budget
    @lru_cache(maxsize=2048)
    def values(p,q):
        rows=[comb(d,i)*L(p+2*s-d,s-i) for i in range(min(s,d)+1)]
        ys=[comb(q+2*r,j) for j in range(r+k+1)]
        return products(p,q,m)+tuple(rows[i]*ys[j] for i,j,e in profiles)
    @lru_cache(maxsize=64)
    def adj(q):
        return tuple(tuple(v for v,(h,l,f) in enumerate(O)
                           if max(0,i+h-d)+e*f < min(q,j+l-2*r))
                     for i,j,e in A)
    def deficit(W,V,edges,witness=False):
        total=sum(W)
        free=list(V)
        left=0
        for u in sorted(range(na),key=lambda u:len(edges[u])):
            w=W[u]
            for v in edges[u]:
                if not w:
                    break
                a=min(w,free[v])
                w-=a
                free[v]-=a
            left+=w
        if not left:
            return 0,[]
        G=nx.DiGraph()
        G.add_nodes_from((-1,-2))
        for u,w in enumerate(W):
            if w:
                G.add_edge(-1,u,capacity=w)
                for v in edges[u]:
                    if V[v]:
                        G.add_edge(u,na+v,capacity=total+1)
        for v,w in enumerate(V):
            if w:
                G.add_edge(na+v,-2,capacity=w)
        c,(side,_) = nx.minimum_cut(G,-1,-2,flow_func=nx.algorithms.flow.preflow_push)
        return total-c,([u for u in range(na) if W[u] and u in side] if witness else [])

    def certify(P,dirs):
        clock()
        stats["domains tried"]+=1
        if not dirs:
            coeffs=[values(*P)]
        elif len(dirs)==1:
            coeffs=diffcol([values(*plus(P,dirs[0],i)) for i in range(m+1)])
        else:
            u,v=dirs
            # Total polynomial degree <= m, including the new-only profiles:
            # (s-i)+j <= m-k+e there. The triangular stencil is exact.
            tr=[diffcol([values(*plus(plus(P,v,j),u,i))
                         for i in range(m+1-j)]) for j in range(m+1)]
            coeffs=[z for h in range(m+1)
                    for z in diffcol([col[h] for col in tr[:m+1-h]])]
        edges=adj(min(P[1],k+1))  # j+l-2r <= k on opposite sides
        good=set(range(m+1))
        for c in coeffs:
            w=c[m+1:m+1+na]
            v=c[m+1+na:]
            assert all(x>=0 for x in w+v)
            good={u for u in good if c[u]>=c[s]}
            if not good:
                return False
            if all(c[u]-c[s]>=sum(w) for u in good):
                continue
            gain,_=deficit(w,v,edges)
            good={u for u in good if c[u]-c[s]>=gain}
            if not good:
                return False
        return True

    def point(P):
        if not certify(P,()):
            p,q=P
            c=values(p,q)
            edges=adj(q)
            gain,keep=deficit(c[m+1:m+1+na],c[m+1+na:],edges,True)
            add={A[u] for u in keep}
            drop={O[v] for u in keep for v in edges[u]}
            keep_profiles=[(i,j,e) for i in range(min(d,s)+1) for e in (0,1)
                           for j in range(min(q+2*r,r+k)+1)
                           if (j<=r and (i,j,e) not in drop) or (i,j,e) in add]
            size=sum(comb(d,i)*L(p+2*s-d,s-i)*comb(q+2*r,j)
                     for i,j,e in keep_profiles)
            om=min(max(0,i+h-d)+e*f+max(0,q+2*r-j-l)
                   for i,j,e in keep_profiles for h,l,f in keep_profiles)
            assert size==c[s]+gain>max(c[:m+1]) and om>=q
            print("COUNTEREXAMPLE (p,q,s,r,k)",(p,q,s,r,k),"n",p+q+2*m+1,
                  "size",size,"all product sizes",c[:m+1],"intersection >=",p,
                  "minimum common omissions",om,"add",sorted(add),"drop",sorted(drop),flush=True)
            raise SystemExit
        stats["points certified"]+=1

    def ray(P,u):
        for t in (0,1,2,4,8,16,32,64,128,256):
            if certify(plus(P,u,t),(u,)):
                stats["rays certified"]+=1
                for j in range(t):
                    point(plus(P,u,j))
                return
        unresolved.append(("ray",P,u))

    def cone(P,u,v,depth):
        if certify(P,(u,v)):
            stats["2D cones certified"]+=1
            return
        if depth>=9:
            unresolved.append(("cone",P,u,v))
            return
        # Disjoint cover: origin, the two open axes, and the interior split
        # according to whether the coefficient of u is >= that of v.
        point(P)
        ray(plus(P,u),u)
        ray(plus(P,v),v)
        w=plus(u,v)
        cone(plus(P,w),u,w,depth+1)
        cone(plus(plus(P,w),v),w,v,depth+1)

    try:
        cone((2,2),(1,0),(0,1),0)
    except Budget:
        unresolved.append(("time budget",))
    return stats,unresolved

start=monotonic()
tasks=[(16,16,3)]+[(16,8,k) for k in range(1,9)]
tasks += [(12,s,k) for s in range(1,13) for k in range(1,s+1)]
tasks += [(20,10,k) for k in range(1,11)]
done=[]
opens=[]
tot=Counter()
for m,s,k in tasks:
    if monotonic()-start>235:
        break
    st,open_domains=cover(m,s,k,min(start+250,monotonic()+14))
    tot.update(st)
    if not open_domains:
        done.append((m,s,k))
    else:
        opens.append(((m,s,k),len(open_domains),open_domains[0]))
    if (m,s,k) in [(16,16,3),(16,8,4),(12,6,3)]:
        print("Whole-quadrant certificate (m,s,k), complete?, partition statistics:",
              (m,s,k),not open_domains,dict(st),flush=True)
print("Whole-quadrant certified (each for EVERY integer p,q>=2):",done)
print("Incomplete:",opens,"unattempted:",len(tasks)-len(done)-len(opens))
print("Aggregate domain counts:",dict(tot))
```
