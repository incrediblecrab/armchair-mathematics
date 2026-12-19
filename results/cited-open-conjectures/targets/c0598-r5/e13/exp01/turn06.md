```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def mask(s): return sum(1<<i for i in s)
E=list(combinations(range(6),2)); F=list(combinations(range(4),2))
def im(x,p): return mask(p[i] for i in bits(x))
def ep(x,p): return mask(E.index(tuple(sorted((p[i],p[j])))) for h in bits(x) for i,j in [E[h]])
def shore(a,b):
    return mask(h for h,(i,j) in enumerate(E) if
                (i<2<=j) or (j<2 and a) or (i>=2 and b>>F.index((i-2,j-2))&1))
def graph(q,w):
    g=[0]*12
    for h,(i,j) in enumerate(E):
        for t,m in ((0,q),(6,w)):
            if m>>h&1: g[t+i]|=1<<(t+j); g[t+j]|=1<<(t+i)
    for i in range(6): g[i]|=1<<(i+6); g[i+6]|=1<<i
    return g

keep={(0,30,512):(2,[8,264,776]),(0,31,512):(2,[8,264,776]),
      (0,31,16384):(4,[32,1056,3104]),(0,63,0):(2,[8,24,56,520]),
      (0,63,512):(2,[8,264,776]),(1,30,512):(2,[8,264,776]),
      (1,31,0):(4,[4,12,32,260,2080]),(1,31,512):(2,[8,264,776]),
      (1,31,16384):(4,[32,1056,3104]),(1,63,0):(2,[8,24,56,520]),
      (1,63,512):(2,[8,264,776]),(1,63,32767):(2,[2016,4040,4056,4088])}
P=list(permutations(range(6)))
shapes=[(a,b,shore(a,b)) for a in (0,1) for b in (0,1,3,7,11,12,13,15,30,31,63)]
surv=[]
for a,b,w in keep:
    q=shore(a,b); cut=None
    for p in P:
        z=ep(q,p); ww=ep(w,p)
        for aa,bb,qq in shapes:
            if z!=qq: continue
            group=[h for h in P if h[0]<2 and h[1]<2 and ep(qq,h)==qq]
            canonical=min(ep(ww,h) for h in group)
            if (aa,bb,canonical) not in keep:
                cut=(aa,bb,canonical); break
        if cut: break
    if cut is None: surv.append((a,b,w))
    print("repartition",(a,b,w),"->",cut,flush=True)
print("survive arbitrary repartition",surv,flush=True)

def domains(q,w):
    out={}
    for a,b,v in surv:
        qq=shore(a,b)
        i,reps=keep[a,b,v]
        inner=[p for p in P if p[0]<2 and p[1]<2 and p[i]==i and ep(qq,p)==qq and ep(v,p)==v]
        rs={im(r,p+tuple(6+j for j in p)) for p in inner for r in reps}
        for p in P:
            if ep(qq,p)!=q or ep(v,p)!=w: continue
            c=im(3|(1<<i),p)
            good={im(r,p+tuple(6+j for j in p)) for r in rs}
            if c not in out: out[c]=good
            else: out[c]&=good
    return out

def induced(g,cap=1):
    n=len(g); allv=(1<<n)-1; out=[]
    def dfs(p,ok):
        u=p[-1]
        if len(p)==6:
            if p[0]<u: out.append(tuple(p))
            return
        for v in bits(ok&g[u]):
            dfs(p+[v],ok&~g[u]&~(1<<v))
            if len(out)>=cap: break
    for i in range(n):
        dfs([i],allv^(1<<i))
        if len(out)>=cap: break
    return out
def append(g,x):
    return [m|(((x>>i)&1)<<len(g)) for i,m in enumerate(g)]+[x]
def fold(g):
    # Delete only true twins, which are exactly reversible as witness copies.
    keep=[]; seen=set()
    for i,m in enumerate(g):
        if m|(1<<i) not in seen: keep.append(i); seen.add(m|(1<<i))
    return [mask(j for j,u in enumerate(keep) if g[v]>>u&1) for v in keep]

def game(g):
    n=len(g); allv=(1<<n)-1; near=[m|1<<j for j,m in enumerate(g)]
    nb=[list(bits(x)) for x in near]
    C=list(combinations_with_replacement(range(n),3)); I={t:k for k,t in enumerate(C)}
    # Separable min over three independent one-step moves, retaining repeats.
    ab=list(combinations_with_replacement(range(n),2)); ai={x:j for j,x in enumerate(ab)}
    stage1=[[I[tuple(sorted((u,j,k)))] for u in nb[i]] for i in range(n) for j,k in ab]
    stage2=[[i*len(ab)+ai[tuple(sorted((v,k)))] for v in nb[j]] for i,j in ab for k in range(n)]
    stage3=[[ai[i,j]*n+v for v in nb[k]] for i,j,k in C]
    @lru_cache(None)
    def N(x):
        y=0
        for i in bits(x): y|=near[i]
        return y
    def reduce(X,ops):
        Y=[]
        for op in ops:
            v=allv
            for j in op:
                v&=X[j]
                if not v: break
            Y.append(v)
        return Y
    T=[allv&~(near[i]|near[j]|near[k]) for i,j,k in C]
    hist=[sum(x.bit_count() for x in T)]
    while True:
        Y=reduce(reduce(reduce([N(x) for x in T],stage1),stage2),stage3)
        Y=[x&y for x,y in zip(T,Y)]
        if Y==T: return hist,sum(bool(x) for x in T),len(C)
        T=Y; hist.append(sum(x.bit_count() for x in T))

def joint(q,w,i,r,dom,budget):
    g=graph(q,w); c=[3|(1<<j) for j in range(2,6)]
    D=[(1<<a)|(1<<u)|(1<<v) for a in (0,1) for u,v in combinations(range(2,6),2)]
    assert all(s in dom for s in c+D) and r in dom[c[i-2]]
    g=append(g,r)
    # Give each existential witness a distinct slot: if a real play reuses
    # a vertex, adjacent true-twin copies realize the slots without creating P6.
    # If the original root itself fits a reverse obligation, use it directly.
    types=[]; required=set()
    for d in D:
        j=13+len(types); types.append(sorted(dom[d])); required.add((12,j))
        for s in c:
            if r in dom[s]: continue
            k=13+len(types); types.append(sorted(dom[s])); required.add((j,k))
    n=13+len(types); seq=0
    def new():
        nonlocal seq
        seq+=1; return seq
    edge={}; fixed={}
    for u,v in combinations(range(n),2):
        if v<13: fixed[u,v]=bool(g[u]>>v&1)
        elif (u,v) in required: fixed[u,v]=True
        else: edge[u,v]=new()
    clauses=[]
    for j,S in enumerate(types,13):
        sel=[new() for x in S]; clauses.append(sel)
        # Distinct masks disagree on a pinned seed edge, so at most one
        # selector can be true without an explicit at-most-one constraint.
        for x,v in zip(S,sel):
            for k in range(12): clauses.append([-v,edge[k,j] if x>>k&1 else -edge[k,j]])
    def value(model,e): return fixed[e] if e in fixed else model[edge[e]-1]>0
    def build(model):
        G=[0]*n
        for e in combinations(range(n),2):
            if value(model,e):
                u,v=e; G[u]|=1<<v; G[v]|=1<<u
        return G
    # Seed-plus-two compatibility is precomputed once for each pair of
    # contact masks; add binary edge implications before lazy full-P6 cuts.
    @lru_cache(None)
    def ok(x,y,b):
        return not induced(append(append(g[:0]+graph(q,w),x),y|(b<<12)))
    strs=[[r]]+types
    pos=seq-sum(map(len,types))
    selectors=[[(r,None)]]
    for S in types:
        selectors.append([(x,pos+j+1) for j,x in enumerate(S)]); pos+=len(S)
    assert pos==seq
    for u,v in combinations(range(12,n),2):
        e=u,v
        for x,sx in selectors[u-12]:
            for y,sy in selectors[v-12]:
                for b in (0,1):
                    if e in fixed and fixed[e]!=b: continue
                    if not ok(x,y,b):
                        cl=[-s for s in (sx,sy) if s is not None]
                        if e not in fixed: cl.append(-edge[e] if b else edge[e])
                        clauses.append(cl)
    rounds=0; paths=0; first=None
    with Solver(name='cadical195',bootstrap_with=clauses) as sol:
        while monotonic()<budget:
            if not sol.solve(): return 'UNSAT',rounds,paths,first,None
            model=sol.get_model(); G=build(model); bad=induced(G,96)
            if not bad:
                H=fold(G); assert not induced(H)
                return 'SAT',rounds,paths,first,H
            for path in bad:
                if first is None: first=path
                cl=[]
                for u,v in combinations(sorted(path),2):
                    if (u,v) in edge:
                        lit=edge[u,v]
                        cl.append(-lit if G[u]>>v&1 else lit)
                sol.add_clause(cl)
            paths+=len(bad); rounds+=1
    return 'budget',rounds,paths,first,None

start=monotonic()
for a,b,w in [(0,63,0),(1,63,0),(1,63,32767)]:
    q=shore(a,b); dom=domains(q,w); i,reps=keep[a,b,w]
    print("case",(a,b,w),"winning-domain sizes",Counter(map(len,dom.values())),flush=True)
    print("example domain",tuple(bits(3|(1<<i))),sorted(dom[3|(1<<i)]),flush=True)
    for r in reps:
        if r not in dom[3|(1<<i)]:
            print("inconsistent root",r); continue
        if monotonic()-start>255: break
        val,n,p,ex,G=joint(q,w,i,r,dom,min(start+268,monotonic()+16))
        print("joint forward+reverse",(a,b,w,i,r),val,"lazy rounds/path cuts",n,p,
              "first induced path",ex,flush=True)
        if G is not None:
            h,success,total=game(G)
            print("actual graph n, preceding masks, three-cop history, nonempty/total",
                  len(G),[m&((1<<j)-1) for j,m in enumerate(G)],h,(success,total),flush=True)
print("seconds",round(monotonic()-start,1))
```
