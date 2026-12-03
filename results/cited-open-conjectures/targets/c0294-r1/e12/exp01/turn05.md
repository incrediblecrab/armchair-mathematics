```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from threading import Timer
from math import comb
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Use a different extremal factor: maximize its cycle lengths in descending
# lexicographic order, NOT the number of cycles it merges in a single move.
# For a cycle B, let O consist of all later cycles and let s be the factor
# successor. On O put i -> j if i -> s(j) in the original graph.
# If B has a Hamilton path y ... x, an alternating path
# x -> s(u1), u1 -> s(u2), ..., uk -> y, with distinct ui in O,
# gives a strictly better factor: reassign these tails, retaining y ... x.
# The resulting permutation cycle containing B also contains s(u1).
# The other resulting cycles may be arbitrarily numerous. Earlier cycles
# are untouched. This proves the obstruction without an ordering theorem.

W=(0,0,3,6,14,22,30,38,75)
def eq(n,s):
    if n==0: return 0 if s==0 else 10**6
    q,r=divmod(abs(s),n)
    return 10**6 if q>8 or (q==8 and r) else (n-r)*W[q]+(r*W[q+1] if r else 0)
@lru_cache(None)
def cutmin(t):
    m=max(i for i in range(8*min(t,20-t)+1) if eq(t,i)+eq(20-t,i)<75)
    q,r=divmod(t,5)
    cross=t*(20-t)-((5-r)*q*(4-q)+r*(q+1)*(3-q))
    return (cross+1)//2-m

def parts(n,hi):
    if not n:
        yield ()
    for k in range(min(n,hi),2,-1):
        for p in parts(n-k,k):
            yield (k,)+p

def build(lens):
    P=IDPool(); F=[]
    e={(v,u):P.id(('e',v,u)) for v in range(20) for u in range(20) if v!=u}
    c=[[P.id(('c',v,j)) for j in range(5)] for v in range(20)]
    def lower(lits,r):
        if r>0:
            F.extend(CardEnc.atleast(lits,r,vpool=P,encoding=EncType.cardnetwrk).clauses)
    for v in range(20):
        F.append(c[v])
        for x,y in combinations(c[v],2): F.append([-x,-y])
        for j in range(1,5): F.append([-c[v][j]]+[c[u][j-1] for u in range(v)])
    for j in range(5):
        F.extend(CardEnc.atmost([c[v][j] for v in range(20)],4,vpool=P,
                                encoding=EncType.seqcounter).clauses)
    for u,v in combinations(range(20),2):
        f,g=e[u,v],e[v,u]
        F.append([-f,-g])
        for j in range(5):
            F.extend(([-c[u][j],-c[v][j],-f],[-c[u][j],-c[v][j],-g],
                      [-c[u][j],c[v][j],f,g]))
    s={}; cycles=[]; start=0
    for k in lens:
        B=tuple(range(start,start+k)); start+=k
        for u,v in zip(B,B[1:]+B[:1]):
            s[u]=v; F.append([e[u,v]])
        for v in B[1:]:
            for j in range(1,5): F.append([-c[B[0]][j]]+c[v][j:])
        cycles.append(B)
    base={e[u,s[u]] for u in range(20)}
    bad={}
    for i,B in enumerate(cycles[:-1]):
        O=tuple(v for D in cycles[i+1:] for v in D)
        reach={(x,u):P.id() for x in B for u in O}
        for x in B:
            for y in B:
                if x!=y: bad[x,y]=P.id()
            for u in O:
                F.append([-e[x,s[u]],reach[x,u]])
                for v in O:
                    if u!=v and u!=s[v]:
                        F.append([-reach[x,u],-e[u,s[v]],reach[x,v]])
                for y in B:
                    if y!=x: F.append([-reach[x,u],-e[u,y],bad[x,y]])
            F.append([-bad[x,s[x]]])
        # Include every HP obtained by reordering up to three consecutive
        # blocks. Omitted base arcs are globally fixed true.
        for cuts in combinations(range(len(B)),3):
            blocks=[]
            for j,t in enumerate(cuts):
                h=cuts[(j+1)%3]
                blocks.append(tuple(B[k%len(B)] for k in range(t+1,(h if h>t else h+len(B))+1)))
            for p in permutations(blocks):
                used={e[p[j][-1],p[j+1][0]] for j in (0,1)}-base
                if used:
                    F.append([-bad[p[-1][-1],p[0][0]]]+[-z for z in sorted(used)])
    # Necessary integer consequences of total W-cost <=74, no PB library.
    # An entire factor cycle, its complement, and each prefix have enough
    # crossing arcs in BOTH directions, independently of their colors.
    sets={frozenset(B) for B in cycles}
    sets.update(frozenset(range(B[-1]+1)) for B in cycles[:-1])
    sets={U if 0 in U else frozenset(range(20))-U for U in sets}
    for U in sorted(sets,key=lambda u:tuple(sorted(u))):
        V=set(range(20))-U
        for A,D in ((U,V),(V,U)):
            lower([e[u,v] for u in sorted(A) for v in sorted(D)],cutmin(len(U)))
    return F,e,c,s,cycles,bad,base

def test(lens,seconds):
    F,e,c,s,cycles,bad,base=build(lens)
    t0=monotonic(); added=0
    # Every additional blocker is an actual HP on B, not an inference
    # from a timed-out Hamilton search. Use endpoint bitmask DP to find
    # short certificates, preferring the base successor.
    with Solver(name='g4',bootstrap_with=F) as sl:
        tm=Timer(seconds,sl.interrupt); tm.daemon=True; tm.start()
        try:
            while monotonic()<t0+seconds:
                sat=sl.solve_limited(expect_interrupt=True)
                if sat is None: break
                if not sat: return ('UNSAT',added,sl.accum_stats()['conflicts'])
                M={z for z in sl.get_model() if z>0}
                out=[sum(1<<v for v in range(20) if u!=v and e[u,v] in M)
                     for u in range(20)]
                cols=tuple(next(j for j,z in enumerate(row) if z in M) for row in c)
                assert all(out[u]>>s[u]&1 for u in range(20))
                assert all((out[u]>>v&1)+(out[v]>>u&1)==(cols[u]!=cols[v])
                           for u,v in combinations(range(20),2))
                fresh=0
                for i,B in enumerate(cycles[:-1]):
                    O=tuple(v for D in cycles[i+1:] for v in D)
                    BM=sum(1<<u for u in B)
                    targets={}
                    for x in B:
                        R={u for u in O if out[x]>>s[u]&1}
                        stack=list(R)
                        while stack:
                            u=stack.pop()
                            for v in O:
                                if v not in R and out[u]>>s[v]&1:
                                    R.add(v); stack.append(v)
                        ys=0
                        for u in R: ys|=out[u]&BM
                        for y in B:
                            if y!=x and ys>>y&1:
                                assert bad[x,y] in M
                                targets[y]=targets.get(y,0)|(1<<x)
                    for y,X in targets.items():
                        # For each permissible last vertex x, try a HP
                        # ending there. Reconstruct as soon as one exists.
                        while X:
                            bit=X&-X; X-=bit; x=bit.bit_length()-1
                            @lru_cache(None)
                            def hp(u,rem):
                                if not rem: return () if out[u]>>x&1 else None
                                opts=out[u]&rem; preferred=1<<s[u]
                                while opts:
                                    b=preferred if opts&preferred else opts&-opts
                                    opts-=b; v=b.bit_length()-1
                                    p=hp(v,rem^b)
                                    if p is not None: return (v,)+p
                                return None
                            mid=hp(y,BM^(1<<y)^bit); hp.cache_clear()
                            if mid is not None:
                                path=(y,)+mid+(x,)
                                used={e[u,v] for u,v in zip(path,path[1:])}-base
                                assert used
                                sl.add_clause([-bad[x,y]]+[-z for z in sorted(used)])
                                fresh+=1
                            if fresh>=12 or monotonic()>t0+seconds: break
                        if fresh>=12 or monotonic()>t0+seconds: break
                    if fresh>=12 or monotonic()>t0+seconds: break
                added+=fresh
                if not fresh and monotonic()<t0+seconds:
                    return ('survives HP growth',added,sum(W[abs(v.bit_count()-8)] for v in out),
                            ''.join(map(str,cols)),tuple(hex(z) for z in out))
        finally: tm.cancel()
        return ('timeout',added,sl.accum_stats()['conflicts'])

types=[p for p in parts(20,20) if len(p)>=2]
print("types",Counter(map(len,types)),"cheap cut bounds",[cutmin(i) for i in range(3,11)],flush=True)
start=monotonic(); stats=Counter(); samples=Counter()
for lens in sorted(types,key=lambda p:(len(p),p)):
    if monotonic()-start>257: break
    ans=test(lens,6 if len(lens)==2 else 3)
    stats[len(lens),ans[0]]+=1
    if ans[0]=='survives HP growth':
        samples[len(lens)]+=1
        if samples[len(lens)]>1: ans=ans[:3]
    print(lens,ans,flush=True)
print("totals",sorted(stats.items()),"elapsed",round(monotonic()-start,1))
```
