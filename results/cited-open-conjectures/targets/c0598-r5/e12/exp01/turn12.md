```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

# In the remaining matching-of-two-cliques seed, after one cop leaves Q
# via a matching edge, keep two cops in Q and one in the private clique P.
# Every one of the 90 distinct such formations can reach every other.
# Thus the union R of winning robber positions for this restricted game
# has a single simultaneous closure condition, not 90 unrelated openings.
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s^=v
def bm(it): return sum(1<<i for i in it)
def proj(m,S): return bm(i for i,j in enumerate(S) if m>>j&1)
def pat(g,S): return bm(i for i,(u,v) in enumerate(combinations(S,2)) if g[u]>>v&1)
E=list(combinations(range(6),2))
def slots(es): return tuple(E.index(t) for t in es)
two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    e=bm(slots(tuple(sorted(t)) for t in zip(p,p[1:])))
    h=proj(e,slots(combinations(range(4),2)))
    u,v=(proj(e,slots((i,j) for i in range(4))) for j in (4,5))
    two[e>>14&1][h][u].add(v)
g=[(63^(1<<i))|(1<<(6+i)) for i in range(6)]+[
    ((63^(1<<i))<<6)|(1<<i) for i in range(6)]
M=[m for m in range(4096) if m&63 and (m&63).bit_count()<=4 and m>>6!=63]
n=len(M); F=(1<<n)-1
seen=[bm(i for i,m in enumerate(M) if m>>s&1) for s in range(12)]
rel=[[F]*n for _ in range(2)]
for S in combinations(range(12),4):
    h=pat(g,S); groups=[F]
    for i in S: groups=[z&~seen[i] for z in groups]+[z&seen[i] for z in groups]
    for link in (0,1):
        for t,ks in two[link].get(h,{}).items():
            z=0
            for k in ks: z|=groups[k]
            for j in bits(groups[t]): rel[link][j]&=~z
comp=[x|y|1<<j for j,(x,y) in enumerate(zip(*rel))]
near=[y|1<<j for j,y in enumerate(rel[1])]
Cs=[(i,j,k) for i,j in combinations(range(6),2) for k in range(6,12)]
safe=[F&~(seen[i]|seen[j]|seen[k]) for i,j,k in Cs]
assert len(safe)==90
ix={m:j for j,m in enumerate(M)}
def orbitkey(m):
    q=m&63; p=m>>6
    return q.bit_count(),p.bit_count(),(q&p).bit_count()
def rank(m):
    q,p,_=orbitkey(m)
    return q+p,q
reps={}
for j,m in enumerate(M): reps.setdefault(orbitkey(m),j)
print("mixed block masks",n,"root orbits",len(reps),
      "incompatible distinct pairs",sum((F&~s).bit_count() for s in comp)//2,flush=True)

def p6(g):
    f=(1<<len(g))-1
    def grow(p,av):
        if len(p)==6: return p
        q=p[-1]; z=g[q]&av
        av &= ~(g[q]|1<<q)
        for i in bits(z):
            h=grow(p+(i,),av)
            if h: return h
    return next((h for i in range(len(g)) if (h:=grow((i,),f^(1<<i)))),None)

def probe(j,limit):
    # Choose a minimum-rank vertex of R; all vertices of R must coexist
    # with that vertex, even those that do not directly reply to it.
    base=comp[j]&bm(i for i,m in enumerate(M) if rank(m)>=rank(M[j]))
    old=-1
    while base!=old:
        old=base
        for s in safe:
            v=s&base
            if not v: return "empty formation",0,()
            for i in bits(base&~v):
                if not near[i]&v: base ^= 1<<i
        if not base>>j&1: return "root gone",base.bit_count(),()
    end=monotonic()+limit
    nodes=0; learned=Counter(); edgevars={}
    with Solver(name="cadical195") as sat:
        idx=list(bits(base)); loc={v:k+1 for k,v in enumerate(idx)}
        def lits(s): return [loc[i] for i in bits(s)]
        sat.add_clause([loc[j]])
        for s in safe: sat.add_clause(lits(s&base))
        # Bulk all static pairwise nogoods before any model search.
        for i in idx:
            for k in bits(base&~comp[i]&((1<<i)-1)):
                sat.add_clause([-loc[i],-loc[k]])
        sat.set_phases([-loc[i] for i in idx])
        def ev(i,k):
            key=tuple(sorted((i,k)))
            if key not in edgevars: edgevars[key]=len(idx)+1+len(edgevars)
            return edgevars[key]
        while monotonic()<end:
            sat.conf_budget(3500)
            res=sat.solve_limited()
            if res is None: continue
            if not res: return "UNSAT",base.bit_count(),(nodes,dict(learned))
            nodes+=1
            model={i for i in sat.get_model() if i>0}
            ids=[i for i in idx if loc[i] in model]
            z=bm(ids)
            violated=0
            for i in ids:
                replies=z&near[i]
                for s in safe:
                    if replies&s: continue
                    r=base&near[i]&s
                    sat.add_clause([-loc[i]]+lits(r))
                    violated+=1
            learned["missing simultaneous replies"]+=violated
            if violated: continue
            # One actual representative per active type. Their mutual edges
            # need not be the edges realizing moves between fibers.
            H=list(g)+[0]*len(ids)
            for k,i in enumerate(ids):
                H[12+k]=M[i]
                for u in bits(M[i]): H[u]|=1<<(12+k)
                for t,v in enumerate(ids[:k]):
                    if not rel[0][i]>>v&1 or (rel[1][i]>>v&1 and edgevars.get((v,i)) in model):
                        H[12+k]|=1<<(12+t); H[12+t]|=1<<(12+k)
            path=p6(H)
            if not path:
                return "P6-free representatives",len(ids),(M[j],[M[i] for i in ids],H[12:])
            clause=[-loc[ids[v-12]] for v in path if v>=12]
            for u,v in combinations(path,2):
                if min(u,v)<12: continue
                i,k=ids[u-12],ids[v-12]
                if (rel[0][i]&rel[1][i])>>k&1:
                    b=ev(i,k); clause.append(-b if H[u]>>v&1 else b)
            sat.add_clause(clause); learned["induced path"]+=1
        return "cutoff",base.bit_count(),(nodes,dict(learned))
t0=monotonic(); hist=Counter(); left=[]; model_example=None
for key,j in sorted(reps.items(),key=lambda kv:(rank(M[kv[1]]),kv[0]),reverse=True):
    if monotonic()-t0>253:
        left.append((key,"unexamined")); continue
    st,k,info=probe(j,3)
    hist[st]+=1
    if st in ("cutoff","P6-free representatives"): left.append((key,st))
    if st=="P6-free representatives" and model_example is None: model_example=info
    print("root (|Q|,|P|,overlap)",key,"mask",M[j],st,k,
          info if st not in ("P6-free representatives",) else "",flush=True)
print("counts",dict(hist),"unresolved",left,"seconds",round(monotonic()-t0,1))
print("first representative graph only (not certified evasive)",model_example)
```
