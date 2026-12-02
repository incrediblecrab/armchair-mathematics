```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc
import gzip, hashlib, json, tempfile, pathlib, threading

# All bounds below concern the heavy bipartite graph, not the underlying digraph.
# For d incident edges at a head, the disjoint L's use at most 7+d vertices:
# exclude the head and its >=4-d light in-neighbors. Dually for R's at a tail.
# A leaf tail forces |L|>=3: if L={u,x}, then d+(x)=3, so d-(x)>3,
# and u needs all four possible out-neighbors, including x. This is a second
# heavy arc out of u. Thus its unique R has size <=7, not 8. Dually for heads.
# In a tree with m edges and f leaves: 10m <= 7(m+1)+2m-f, so m<=7-f<=5.
# For z=0, h=10 therefore forces two five-edge paths (three vertices per color).
# z=1 needs h>=12 but has only 13 heavy copies; h<=5*(13-h) is incompatible.
# For h=9 only (a,b,z,q)=(6,6,0,3) survives the degree bounds. For h=10 on
# 6+6 the solver covers q=3 and q=4 together without fixing the interface.
start=monotonic()
work=pathlib.Path(tempfile.mkdtemp(prefix="mader-skeleton-"))
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b

@lru_cache(None)
def trees(m):
    if not m: return [(0,1,()),(1,0,(0,))]
    seen=set()
    for g in nx.nonisomorphic_trees(m+1):
        if m+sum(d==1 for _,d in g.degree)>7: continue
        colors=nx.bipartite.color(g)
        for k in (0,1):
            t=[i for i in g if colors[i]==k]; c=[i for i in g if colors[i]!=k]
            rows=min(tuple(sorted(sum(1<<j for j,v in enumerate(p) if g.has_edge(i,v))
                                  for i in t)) for p in permutations(c))
            seen.add((len(t),len(c),rows))
    return sorted(seen)

def forests(h):
    for ms in combinations_with_replacement(range(6),12-h):
        if sum(ms)!=h: continue
        for parts in product(*(trees(m) for m in ms)):
            if any(ms[i]==ms[i+1] and parts[i]>parts[i+1] for i in range(len(ms)-1)): continue
            if sum(t for t,c,r in parts)!=6 or sum(c for t,c,r in parts)!=6: continue
            rows=[]; off=0
            for t,c,rs in parts:
                rows.extend(x<<off for x in rs); off+=c
            yield tuple(rows),ms

F={h:list(forests(h)) for h in (10,9)}
print("surviving heavy skeletons (tail and head colors distinguished):",
      {h:dict(Counter(ms for rows,ms in v)) for h,v in F.items()},flush=True)
print("remaining interface IDs from turn 1: 07 at h=9; 07--11 at h=10; all others violate tree/degree bounds",flush=True)
V=range(12); X=range(6); Y=range(6,12); ALL=4095
DS=[sum(1<<t for t in s) for k in range(3) for s in combinations(V,k)]
def flood(out,mask,i):
    a=b=1<<i
    while b:
        x=b&-b; b^=x
        c=out[x.bit_length()-1]&mask&~a; a|=c; b|=c
    return a
def failures(out):
    rev=[sum(1<<i for i in V if out[i]>>j&1) for j in V]
    ans=set()
    for s in DS:
        alive=ALL^s; i=next(bits(alive))
        for t,arr in enumerate((out,rev)):
            l=flood(arr,alive,i); r=alive^l
            if r: ans.add((r,l) if t else (l,r))
    return sorted(ans)

def certificate(out):
    g=nx.DiGraph()
    g.add_nodes_from(V); g.add_edges_from((i,j) for i in V for j in bits(out[i]))
    passed=[s for s in DS if nx.is_strongly_connected(g.subgraph(list(bits(ALL^s))))]
    deg=[(g.in_degree(i),g.out_degree(i)) for i in V]
    assert len(passed)==79 and all(min(p)>=3 and max(p)>3 for p in deg)
    cuts=[]
    for i,j in sorted(g.edges):
        arr=out.copy(); arr[i]^=1<<j
        for s in DS:
            if s&((1<<i)|(1<<j)): continue
            l=flood(arr,ALL^s,i); r=ALL^s^l
            if r>>j&1:
                assert [(u,v) for u in bits(l) for v in bits(out[u]&r)]==[(i,j)]
                cuts.append((i,j,l,s,r)); break
        else: raise AssertionError((i,j))
    print("SOLUTION",dict(out=out,degree_in_out=deg,passed=passed,cuts_uvLSR=cuts),flush=True)

def build(rows):
    P=IDPool(start_from=2); f=[[1]]
    def cl(*a):
        if 1 not in a:
            f.append(list(dict.fromkeys(l for l in a if l!=-1)))
    def bound(lits,lo,hi):
        l=list(lits); n=l.count(1); lo-=n; hi-=n
        l=[x for x in l if abs(x)>1]
        if hi<0 or lo>len(l) or hi<lo: cl(); return
        for sign,m in ((1,hi),(-1,len(l)-lo)):
            if m>=len(l): continue
            if len(l)<=11:
                for t in combinations(l,m+1): cl(*(-sign*x for x in t))
            else:
                f.extend(CardEnc.atmost([sign*x for x in l],bound=m,vpool=P).clauses)
    A={(i,j):(-1 if i==j else (1 if rows[i-6]>>j&1 else -1) if i in Y and j in X else P.id())
       for i in V for j in V}
    E=[(i,j) for i in Y for j in X if A[i,j]==1]; h=len(E)
    for i in V:
        bound([A[i,j] for j in V],3 if i in X else 4,3 if i in X else 4+h-9)
        bound([A[j,i] for j in V],3 if i in Y else 4,3 if i in Y else 4+h-9)
    bound([A[i,j] for i in X for j in Y],3,h-6)
    if h==9:
        for i in X: bound([A[i,j] for j in Y],0,1)
        for j in Y: bound([A[i,j] for i in X],0,1)

    # Compute allowed side sizes by exact per-component integer enumeration.
    # An edge spends |L|-1 at its head and |R|-1=8-(|L|-1) at its tail.
    G=nx.Graph(); G.add_edges_from(E); limits={}
    for comp in nx.connected_components(G):
        es=[e for e in E if e[0] in comp]; used=Counter(); opts=[set() for e in es]
        def rec(k,vs):
            if k==len(es):
                for o,v in zip(opts,vs): o.add(v+1)
                return
            i,j=es[k]
            for d in range(1,8):
                if used[i]+8-d>7-(G.degree(i)==1) or used[j]+d>7-(G.degree(j)==1): continue
                used[i]+=8-d; used[j]+=d
                rec(k+1,vs+[d])
                used[i]-=8-d; used[j]-=d
        rec(0,[])
        for e,o in zip(es,opts):
            if not o: cl(); return A,P,f
            limits[e]=min(o),max(o)

    Ls={}; Rs={}
    for i,j in E:
        O=[t for t in V if t!=i and t!=j]
        L=[-1]*12; R=L.copy(); S=L.copy(); L[i]=R[j]=1
        Ls[i,j]=L; Rs[i,j]=R
        for t in O:
            L[t],S[t],R[t]=[P.id() for _ in range(3)]
            bound([L[t],S[t],R[t]],1,1)
        bound(S,2,2)
        lo,hi=limits[i,j]
        bound(L,lo,hi); bound(R,10-hi,10-lo)
        for u in V:
            for v in V:
                if (u,v)!=(i,j): cl(-L[u],-A[u,v],-R[v])
        for reverse,side,end in ((False,L,i),(True,R,j)):
            for t in [end]+O:
                gs=[]
                for x in O:
                    a=A[t,x] if reverse else A[x,t]
                    if a==-1: continue
                    if a==1: gs.append(side[x]); continue
                    g=P.id(); cl(-g,side[x]); cl(-g,a); gs.append(g)
                cl(-S[t] if t!=end else -1,*gs)
    for e,g in combinations(E,2):
        sides=Ls if e[1]==g[1] else Rs if e[0]==g[0] else None
        if sides:
            for t in V: cl(-sides[e][t],-sides[g][t])
    return A,P,f

def solve(rows,seconds):
    A,P,f=build(rows)
    with Solver(name='g4',bootstrap_with=f,with_proof=True) as sol:
        timer=threading.Timer(seconds,sol.interrupt); timer.daemon=True; timer.start()
        rounds=0
        try:
            while True:
                ret=sol.solve_limited(expect_interrupt=True)
                if ret is None: return 'timeout',rounds,sol.accum_stats()['conflicts']
                if not ret:
                    trace=sol.get_proof() or []
                    if not trace or trace[-1].strip()!='0': trace.append('0')
                    cnf=('p cnf %d %d\n'%(P.top,len(f))+''.join(' '.join(map(str,c))+' 0\n' for c in f)).encode()
                    proof=('\n'.join(trace)+'\n').encode()
                    name='H-'+'-'.join(map(str,rows))
                    for suffix,data in [('cnf',cnf),('drup',proof)]:
                        (work/(name+'.'+suffix+'.gz')).write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
                    return 'trace',rounds,len(trace),hashlib.sha256(proof).hexdigest()[:16]
                vals=set(x for x in sol.get_model() if x>0)
                out=[sum(1<<j for j in V if A[i,j] in vals) for i in V]
                bad=failures(out)
                if not bad:
                    certificate(out); return 'SAT',rounds
                for l,r in bad:
                    c=sorted({A[i,j] for i in bits(l) for j in bits(r)}-{-1})
                    assert 1 not in c
                    f.append(c); sol.add_clause(c)
                rounds+=1
        finally: timer.cancel()

stats=Counter()
for h in (10,9):
    for idx,(rows,ms) in enumerate(F[h]):
        if monotonic()-start>267: break
        ans=solve(rows,8 if h==10 else 4)
        stats[h,ans[0]]+=1
        print(h,idx,rows,ans,'t',round(monotonic()-start,1),flush=True)
        if ans[0]=='SAT': break
    if stats[h,'SAT']: break
print("summary",stats,"proof bytes (gzip, CNF included)",sum(p.stat().st_size for p in work.iterdir()))
```
