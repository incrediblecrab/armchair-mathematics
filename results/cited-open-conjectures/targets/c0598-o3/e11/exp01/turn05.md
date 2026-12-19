```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))
b1={}; b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]): h[i]|=1<<j; h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S: a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n: return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad: u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def structure(h,s,top,dom=True):
    n=len(h); T=traces(h); nt=len(T)
    tv=dict(zip(T,range(top[0]+1,top[0]+nt+1))); top[0]+=nt
    U=(1<<nt)-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    ok=[[U]*nt for _ in range(2)]
    for S in cb(range(n),4):
        k=key(h,S)
        if k not in b2[0] and k not in b2[1]: continue
        g=groups(U,cols,S)
        for e in range(2):
            f=[0]*16
            for a,b in b2[e].get(k,()): f[a]|=g[b]
            for a,v in enumerate(f):
                if v:
                    for i in bits(g[a]): ok[e][i]&=~v
    for i,t in enumerate(T):
        for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):
            s.add_clause([-tv[t],-tv[T[j]]])
    pin=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
    R=pin+[t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1]))]
    return tv,R

def game(h,s,top,guard=None):
    n=len(h); T=traces(h)
    tv,R=structure(h,s,top)
    C=list(cr(range(n),3)); idx={c:i for i,c in enumerate(C)}
    nb=[tuple(bits(a|1<<j)) for j,a in enumerate(h)]
    M=[tuple({idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))}) for c in C]
    full=(1<<(n+len(T)))-1
    W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    def var(): top[0]+=1; return top[0]
    sv=[{r:var() for r in bits(w)} for w in W]
    for row in sv:
        s.add_clause(([-guard] if guard else [])+list(row.values()))
        for r,v in row.items():
            if r>=n: s.add_clause([-v,tv[T[r-n]]])
    for d,row in enumerate(sv):
        aux={}
        for c in M[d]:
            if c==d: continue
            for r,v in sv[c].items():
                a=W[d]&R[r]
                if a not in aux:
                    if a.bit_count()==1: aux[a]=row[a.bit_length()-1]
                    else:
                        aux[a]=var()
                        s.add_clause([-aux[a]]+[row[j] for j in bits(a)])
                s.add_clause([-v,aux[a]])
    return tv,C,sv

def linktypes(t,parent,child,s):
    guard=parent[t]; n=t.bit_length()
    # parent here always has eight pins, including vertex 7.
    for q,p in parent.items():
        a=[child[v] for v in (q,q+256) if v in child]
        if q!=t:s.add_clause([-guard,-p]+a)
        for v in a:s.add_clause([-guard,-v,p])

def run(y):
    start=monotonic(); h=add(add(cycle,42),64+y)
    required=[((1,2,3),5),((0,2,4),6),((1,3,5),7)]
    with Solver(name='g4') as s:
        top=[0]; tv,C,sv=game(h,s,top)
        for c,r in required:s.add_clause([sv[C.index(c)][r]])
        T=traces(h); children={}
        for t in T:
            k=add(h,t); vv,R=structure(k,s,top)
            linktypes(t,tv,vv,s)
            # If present, a representative pin and any other two pins fail to dominate.
            for i,j in cb(range(8),2):
                cov=R[i]|R[j]|R[8]
                if cov&511==511:
                    s.add_clause([-tv[t]]+[v for a,v in vv.items() if not a&mask([i,j,8])])
            children[t]=vv
        s.conf_budget(30000)
        res=s.solve_limited()
        print("y",y,"all structural lifts",res,"types",len(T),"vars",top[0],"sec",round(monotonic()-start,1),flush=True)
        if res is not True: return
        selected=[]
        # Full game lifts with projections, reusing structural lifts for their types.
        for _ in range(55):
            model=set(x for x in s.get_model() if x>0)
            pool=[t for t in T if tv[t] in model and t not in selected]
            if not pool or monotonic()-start>109: break
            # Favour types available to the robber against many pinned cop triples.
            t=max(pool,key=lambda t:(sum((sv[j].get(8+T.index(t),0) in model) for j in range(len(C))),-t.bit_count(),-t))
            selected.append(t)
            k=add(h,t); u,D,sw=game(k,s,top,tv[t])
            for a,v in u.items():
                w=children[t][a]
                s.add_clause([-v,w]); s.add_clause([-w,v])
            mapping=list(range(8))+[8+T.index(t)]+[8+T.index(a&255) for a in traces(k)]
            for c,row in zip(C,sv):
                sub=sw[D.index(c)]
                proj={r:[] for r in row}
                for r,v in sub.items():proj[mapping[r]].append(v)
                for r,p in row.items():
                    s.add_clause([-tv[t],-p]+proj[r])
                    for w in proj[r]:s.add_clause([-tv[t],-w,p])
            s.conf_budget(20000)
            res=s.solve_limited()
            if res is not True or len(selected)%8==0:
                print("y",y,"game lifts",len(selected),"status",res,"selected",selected,
                      "vars",top[0],"sec",round(monotonic()-start,1),flush=True)
            if res is not True:return
        print("y",y,"remaining SAT relaxation after",selected,flush=True)
for y in [0,21]:run(y)
```
