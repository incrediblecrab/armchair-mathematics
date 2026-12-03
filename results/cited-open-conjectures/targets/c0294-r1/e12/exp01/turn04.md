```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Necessary conditions for a TWO-cycle minimum factor. Fix both cycles,
# then forbid every exchange of <=4 successors that merges them or makes
# the shorter cycle shorter. No cycle-factor ordering theorem is assumed.
# Also forbid a 5-tail merge obtained by first rerouting THREE edges
# within one cycle and then splicing the two cycles with a 2-switch.
W=(0,0,3,6,14,22,30,38,75)
def eq(n,s):
    q,r=divmod(abs(s),n)
    return 10**6 if q>8 or q==8 and r else (n-r)*W[q]+(r*W[q+1] if r else 0)
def maxcheap(n):
    return max(s for s in range(8*min(n,20-n)+1) if eq(n,s)+eq(20-n,s)<75)

def sizes(succ):
    todo=(1<<len(succ))-1; ans=[]
    while todo:
        v=(todo&-todo).bit_length()-1; k=0
        while todo>>v&1:
            todo^=1<<v; v=succ[v]; k+=1
        ans.append(k)
    return sorted(ans)

@lru_cache(None)
def ders(k):
    return tuple(p for p in permutations(range(k)) if all(i!=j for i,j in enumerate(p)))

def build(a,b,mode):
    n=a+b; P=IDPool()
    e={(v,u):P.id(('e',v,u)) for v in range(n) for u in range(n) if v!=u}
    c=[[P.id(('c',v,j)) for j in range(5)] for v in range(n)]
    F=[]
    def card(lits,bound,lower=False):
        if lower:
            if bound<=0: return
            if bound>len(lits): F.append([]); return
        else:
            if bound>=len(lits): return
            if bound<0: F.append([]); return
        method=CardEnc.atleast if lower else CardEnc.atmost
        F.extend(method(lits,bound,vpool=P,encoding=EncType.cardnetwrk).clauses)
    for v in range(n):
        F.append(c[v])
        for x,y in combinations(c[v],2): F.append([-x,-y])
        for j in range(1,5): F.append([-c[v][j]]+[c[u][j-1] for u in range(v)])
    for j in range(5):
        col=[c[v][j] for v in range(n)]
        card(col,4)
        if n==20: card(col,4,True)
    # Rotate second cycle to start at a vertex of its least occurring color
    # index (least index present, not necessarily least frequent).
    for v in range(a+1,n):
        for j in range(1,5): F.append([-c[a][j]]+c[v][j:])
    for u,v in combinations(range(n),2):
        f,g=e[u,v],e[v,u]
        F.append([-f,-g])
        for j in range(5):
            F.extend(([-c[u][j],-c[v][j],-f],[-c[u][j],-c[v][j],-g],
                      [-c[u][j],c[v][j],f,g]))
    s=tuple(list(range(1,a))+[0]+list(range(a+1,n))+[a])
    base={e[u,s[u]] for u in range(n)}
    F.extend([x] for x in sorted(base))
    cnt=Counter()
    for k in (2,3,4):
        for T in combinations(range(n),k):
            if T[0]>=a or T[-1]<a: continue
            for p in ders(k):
                if any(T[i]==s[T[j]] for i,j in enumerate(p)): continue
                q=list(s)
                for i,j in enumerate(p): q[T[i]]=s[T[j]]
                ll=sizes(q)
                if len(ll)==1 or len(ll)==2 and ll[0]<a:
                    F.append([-e[u,q[u]] for u in T]); cnt[k]+=1
    # A 3-edge reconnection of a directed cycle can itself be Hamiltonian
    # on that cycle. Only NEW splice positions need to be considered.
    for side,other in [(range(a),range(a,n)),(range(a,n),range(a))]:
        for T in combinations(side,3):
            for p in ders(3):
                q=list(s)
                for i,j in enumerate(p): q[T[i]]=s[T[j]]
                if any(u==q[u] for u in T) or sizes(q)!=[a,b]: continue
                for u in T:
                    for v in other:
                        used=[e[z,q[z]] for z in T if z!=u]+[e[u,s[v]],e[v,q[u]]]
                        # q[u] is removed by the splice: actually only FOUR
                        # nonbase arcs remain. These clauses already occur
                        # in the exhaustive four-tail loop.
                        assert len(used)==4
    if mode=='pair':
        for flip in (False,True):
            card([e[v,u] if flip else e[u,v] for u in range(a) for v in range(a,n)],5,True)
    else:
        assert n==20
        # The two signed end sums are negatives of each other and affordable
        # only up to maxcheap(a). The internal edge count depends on colors.
        # Equivalently |outcut-incut|<=2*maxcheap(a), counting absent
        # cross edges as zero; the signed difference encoding is exact.
        f=[e[u,v] for u in range(a) for v in range(a,n)]
        g=[e[v,u] for u in range(a) for v in range(a,n)]
        for x,y in ((f,g),(g,f)):
            card(x+[-z for z in y],a*b+2*maxcheap(a))
        # Also impose the actual convex charge, not just the end relaxation.
        # z[v,t] is forced true whenever |d(v)-8| >= t. A cardinality
        # network sorts outgoing literals: use the unary totalizer instead
        # and a second totalizer for incoming literals (same-class nonedges
        # must not be counted as incoming).
        from pysat.card import ITotalizer
        from pysat.pb import PBEnc
        lit=[]; wt=[]
        for v in range(n):
            rails=[]
            for vec in ([e[v,u] for u in range(n) if u!=v],
                        [e[u,v] for u in range(n) if u!=v]):
                with ITotalizer(lits=vec,ubound=15,top_id=P.top) as tot:
                    F.extend(tot.cnf.clauses); rails.append(tuple(tot.rhs)); P.top=tot.top_id
            for t in range(2,9):
                z=P.id()
                for rail in rails: F.append([-rail[8+t-1],z])
                lit.append(z); wt.append(W[t]-W[t-1])
        try:
            enc=PBEnc.atmost(lits=lit,weights=wt,bound=74,top_id=P.top)
            F.extend(enc.clauses); P.top=enc.nv
        except Exception as ex:
            raise RuntimeError("weighted charge encoding unavailable") from ex
    return F,e,c,s,cnt

# PBEnc needs pypblib on some installations. Fall back to an exact
# sequential threshold DP if it wasn't bundled.
try:
    from pysat.pb import PBEnc as _pb
except (ImportError,AssertionError):
    import types,sys
    class PBEnc:
        @staticmethod
        def atmost(lits,weights,bound,top_id):
            cls=[]; prev={}; nv=top_id
            for z,k in zip(lits,weights):
                vals=sorted(set(prev)|{min(k,bound+1)}|{min(t+k,bound+1) for t in prev})
                cur={}
                for t in vals:
                    nv+=1; cur[t]=nv
                    if t in prev: cls.append([-prev[t],nv])
                cls.append([-z,cur[min(k,bound+1)]])
                for t,x in prev.items(): cls.append([-z,-x,cur[min(t+k,bound+1)]])
                prev=cur
            if bound+1 in prev: cls.append([-prev[bound+1]])
            return types.SimpleNamespace(clauses=cls,nv=nv)
    m=types.ModuleType('pysat.pb'); m.PBEnc=PBEnc; sys.modules['pysat.pb']=m

def test(a,b,mode,limit):
    F,e,c,s,cnt=build(a,b,mode); n=a+b
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as sl:
        tm=Timer(limit,sl.interrupt); tm.daemon=True; tm.start()
        try: ans=sl.solve_limited(expect_interrupt=True)
        finally: tm.cancel()
        if ans is None:
            return ("timeout",sl.accum_stats()['conflicts'])
        if not ans:
            pr=sl.get_proof() or []
            return ("UNSAT",len(F),len(pr),sha256('\n'.join(pr).encode()).hexdigest()[:20])
        mo={i for i in sl.get_model() if i>0}
        cols=tuple(next(i for i,v in enumerate(row) if v in mo) for row in c)
        out=[sum(1<<j for j in range(n) if j!=i and e[i,j] in mo) for i in range(n)]
        assert all(out[i]>>s[i]&1 for i in range(n))
        assert all(((out[i]>>j&1)+(out[j]>>i&1))==(cols[i]!=cols[j])
                   for i,j in combinations(range(n),2))
        f=sum((v>>a).bit_count() for v in out[:a])
        g=sum((v&((1<<a)-1)).bit_count() for v in out[a:])
        cost=sum(W[abs(x.bit_count()-8)] for x in out) if n==20 else None
        if mode=='cheap': assert cost<75 and abs(f-g)<=2*maxcheap(a)
        # Exact Hamilton check, preferentially traversing base edges.
        @lru_cache(None)
        def dfs(v,rem):
            if not rem: return () if out[v]&1 else None
            opts=out[v]&rem; first=1<<s[v]
            while opts:
                bit=first if opts&first else opts&-opts
                opts^=bit; u=bit.bit_length()-1
                path=dfs(u,rem^bit)
                if path is not None: return (u,)+path
            return None
        path=dfs(0,(1<<n)-2); dfs.cache_clear()
        if path is not None:
            p=(0,)+path
            delta=sum(s[u]!=v for u,v in zip(p,p[1:]+p[:1]))
        else: delta=None
        return ("SAT",f,g,"cost/75",cost,"Hamilton nonbase arcs",delta,
                ''.join(map(str,cols)),tuple(hex(z) for z in out))

start=monotonic()
for a,b in [(3,3),(3,4),(3,5),(4,4),(3,6),(4,5),(3,7),(5,5),(4,6),(3,8)]:
    print("short-switch pair capacity test",a,b,test(a,b,'pair',3),flush=True)
for a in range(3,11):
    print("cheap minimum two-cycle relaxation",a,20-a,test(a,20-a,'cheap',17),flush=True)
print("elapsed",round(monotonic()-start,1))
```
