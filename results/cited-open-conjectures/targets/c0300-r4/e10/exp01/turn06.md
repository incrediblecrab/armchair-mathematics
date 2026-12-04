```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
import networkx as nx

start = monotonic()
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,x in enumerate(A) for j in bits(x) if i<j)
    return G

def oracle(A):
    @lru_cache(None)
    def f(m):
        if not m: return 0
        z=m&-m
        return max(f(m^z),1+f((m^z)&~A[z.bit_length()-1]))
    return f

def key(A):
    N=[tuple(bits(x)) for x in A]
    def visit(c):
        while True:
            sig=[(c[i],tuple(sorted(c[j] for j in ns))) for i,ns in enumerate(N)]
            idx={s:k for k,s in enumerate(sorted(set(sig)))}
            nc=tuple(idx[s] for s in sig)
            stable=len(set(c))==len(idx)
            c=nc
            if stable: break
        cells=[[] for _ in idx]
        for i,k in enumerate(c): cells[k].append(i)
        if len(cells)==len(A):
            return tuple(sum(1<<c[j] for j in N[C[0]]) for C in cells)
        C=min((C for C in cells if len(C)>1),key=len)
        return min(visit(c[:i]+(len(cells),)+c[i+1:]) for i in C)
    return visit(tuple(x.bit_count() for x in A))

lo=lambda n:(3*n+7)//8
small={}
for G in nx.graph_atlas_g():
    if not len(G) or not nx.is_connected(G) or max(dict(G.degree()).values())>3: continue
    if any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]: continue
    A=tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
    small.setdefault((len(A),oracle(A)((1<<len(A))-1)),[]).append(A)

def join(P):
    R,cm=[],[]
    for H in P:
        off=len(R)
        cm.append(((1<<len(H))-1)<<off)
        R.extend(x<<off for x in H)
    return tuple(R),cm

@lru_cache(None)
def parts(n,a,k,smin=1):
    if not n: return ((),) if not a else ()
    if not k or a<lo(n): return ()
    out=[]
    for s in range(smin,n+1):
        if 0<n-s<s: continue
        for b in range(lo(s),min(s,a-lo(n-s))+1):
            tails=parts(n-s,a-b,k-1,s)
            if tails:
                for H in conn(s,b):
                    out.extend((H,)+t for t in tails if not t or len(t[0])!=s or H<=t[0])
    return tuple(out)

@lru_cache(None)
def conn(n,a,cubic=False):
    if n<=7:
        return tuple(H for H in small.get((n,a),()) if cubic or min(x.bit_count() for x in H)<3)
    out,seen=[],set()
    for d in range(1,4 if cubic and n%2==0 else 3):
        r=n-d-1
        full=(1<<r)-1
        for b in range(max(lo(r),a-d),min(a-1,r)+1):
            for P in parts(r,b,2*d):
                R,cm=join(P)
                deg=[x.bit_count() for x in R]
                if sum(max(0,d-t) for t in deg)>2*d: continue
                need=[sum(1<<i for i,t in enumerate(deg) if d-t>=j) for j in (1,2,3)]
                cap=[sum(1<<i for i,t in enumerate(deg) if 3-t>=j) for j in (1,2,3)]
                L=[sum(1<<i for i in U) for k in range(d-1,3)
                   for U in combinations(bits(cap[0]),k) if k<2 or not R[U[0]]&(1<<U[1])]
                f=oracle(R)
                for links in combinations_with_replacement(L,d):
                    one=two=three=0
                    for x in links:
                        three|=two&x
                        two|=one&x
                        one|=x
                    if any(z&~c or h&~z for z,c,h in zip((one,two,three),cap,need)): continue
                    if any(not m&one for m in cm): continue
                    best=1+b
                    if d==2: best=max(best,2+f(full^one))
                    if d==3: best=max(best,3+f(full^one),
                                      *(2+f(full^(x|y)) for x,y in combinations(links,2)))
                    if best!=a: continue
                    A=list(R)+[0]*(d+1)
                    for j,x in enumerate(links,r):
                        A[j]=x|(1<<(n-1))
                        A[-1]|=1<<j
                        for i in bits(x): A[i]|=1<<j
                    deg2=[x.bit_count() for x in A]
                    t=sum(deg2[j] for j in range(r,n-1))
                    if any(deg2[i]==d and sum(deg2[j] for j in bits(A[i]))<t
                           for i in range(n-1)): continue
                    A=tuple(A)
                    h=key(A)
                    if h not in seen:
                        seen.add(h)
                        if nx.check_planarity(graph(A))[0]: out.append(A)
                f.cache_clear()
    return tuple(out)

def minimal(ms):
    H=[]
    for m in sorted(set(ms),key=lambda x:(x.bit_count(),x)):
        if not any(z&m==z for z in H): H.append(m)
    return tuple(H)

# Component-local deletion table. A claw's union is a product of local
# port deletions. To force a maximum set to miss d, it is enough and
# necessary that the local maximum sets of d's component all miss d.
@lru_cache(None)
def table(A):
    n=len(A)
    full=(1<<n)-1
    f=oracle(A)
    a=f(full)
    ports=[i for i,x in enumerate(A) if x.bit_count()<3]
    cube=[i for i,x in enumerate(A) if x.bit_count()==3]
    rows=[]
    for k in range(min(6,len(ports))+1):
        for P in combinations(ports,k):
            U=sum(1<<i for i in P)
            rem=full^U
            best=f(rem)
            safe=sum(1<<i for i in cube if 1+f(rem&~A[i]&~(1<<i))<best)
            rows.append((U,a-best,safe))
    f.cache_clear()
    return rows

@lru_cache(None)
def local_planar(A,U):
    if U.bit_count()<=1: return True
    G=graph(A)
    G.add_edges_from((len(A),i) for i in bits(U))
    return nx.check_planarity(G)[0]

def screen(P):
    A,cm=join(P)
    n=len(A)
    cap2=sum(1<<i for i,x in enumerate(A) if x.bit_count()<=1)
    assert min(x.bit_count() for x in A)>=1
    cubic=sum(1<<i for i,x in enumerate(A) if x.bit_count()==3)
    closed=[x|(1<<i) for i,x in enumerate(A)]
    off=[(m&-m).bit_length()-1 for m in cm]
    # Generate only Pareto-minimal unions for each required (drop,D).
    @lru_cache(None)
    def local_options(j,drop,D):
        H=P[j]
        return tuple(U for U in minimal(U for U,t,safe in table(H)
                                        if t>=drop and (t>drop or not D&~safe))
                     if local_planar(H,U))
    @lru_cache(None)
    def unions(D,marked):
        out=[]
        # Either one component loses two, or two components lose one,
        # or exactly one loss suffices and every local maximum avoids D.
        patterns=[]
        for j in range(len(P)):
            v=[0]*len(P)
            v[j]=2
            patterns.append((v,0))
            if not marked:
                w=v[:]
                w[j]=1
                patterns.append((w,D))
            for k in range(j):
                w=v[:]
                w[j]=w[k]=1
                patterns.append((w,0))
        for drops,avoid in patterns:
            choices=[]
            for j,h in enumerate(drops):
                d=(avoid&cm[j])>>off[j]
                if not d:
                    opts=local_options(j,h,0)
                else:
                    # For a one-loss allocation the selected drop distribution
                    # is exact, unless some component loses extra (also safe).
                    opts=local_options(j,h,d)
                if not opts: break
                choices.append(opts)
            else:
                for p in product(*choices):
                    if sum(x.bit_count() for x in p)<=6:
                        out.append(sum(x<<o for x,o in zip(p,off)))
        return minimal(out)
    G=graph(A)
    @lru_cache(None)
    def planar(us):
        H=G.copy()
        for j,U in enumerate(us,n): H.add_edges_from((j,i) for i in bits(U))
        return nx.check_planarity(H)[0]
    @lru_cache(None)
    def alloc(m,F,K):
        families=(K,)*m+(F,)*(3-m)
        def dfs(i,one,two,chosen):
            if i==3: return planar(tuple(sorted(chosen)))
            for U in families[i]:
                if i and families[i]==families[i-1] and U<chosen[-1]: continue
                if U&one&~cap2 or U&two: continue
                z=chosen+(U,)
                if i==1 and not planar(tuple(sorted(z))): continue
                if dfs(i+1,one|U,two|(one&U),z): return True
            return False
        return dfs(0,0,0,())
    K=unions(0,True)
    result=[]
    for m in range(4):
        if m and not K: continue
        for D0 in combinations(bits(cubic),3-m):
            if any(closed[i]&closed[j] for i,j in combinations(D0,2)): continue
            D=sum(1<<i for i in D0)
            F=unions(D,False) if m<3 else ()
            if alloc(m,F,K): result.append((m,D))
    return A,result

# The small components have minimum possible alpha in each of these
# partitions. A cubic component not attached to any claw must be tight.
profiles=[(2,2,8,8),(2,2,16),(2,5,5,8),(2,5,13),(2,8,10),(2,18),
          (4,8,8),(4,16),(5,5,5,5),(5,5,10),(5,7,8),(5,15),(7,13),(8,12),(10,10)]
for sizes in profiles:
    hist=Counter()
    survivors=[]
    for P in product(*(conn(n,lo(n),n%8==0) for n in sizes)):
        if any(len(x)==len(y) and x>y for x,y in zip(P,P[1:])): continue
        A,res=screen(P)
        hist[tuple(sorted({m for m,D in res}))]+=1
        if res:
            g6=nx.to_graph6_bytes(graph(A),header=False).strip().decode()
            survivors.append((g6,[(m,hex(D)) for m,D in res]))
    print("complete",sizes,"profile -> cores",sorted(hist.items()),
          "surviving (core,m,D) count",sum(len(s) for _,s in survivors),
          "elapsed",round(monotonic()-start,1),flush=True)
    # Graph6 and D refer to the same vertex numbering; no disk state needed.
    if len(survivors)<=25:
        for record in survivors: print("KEEP",repr(record),flush=True)
    elif survivors:
        print("first of",len(survivors),repr(survivors[0]),flush=True)
    if monotonic()-start>260: break
```
