```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Solver, Minisat22

start = monotonic()
V = range(9)
X, Y = {1, 3, 4, 8}, {2, 5, 7}
plant = (1, 5)
E = [(u, v) for u in V for v in V if u != v and
     (u not in X or v not in Y or (u, v) == plant)]
M = len(E)
pid = E.index(plant) + 1
def mask(it):
    return sum(1 << x for x in it)
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

gs = []
for a,b,c in product(permutations((3,4,8)), permutations((0,6)), permutations((2,7))):
    g = list(V)
    for i,j in zip((3,4,8,0,6,2,7), a+b+c):
        g[i] = j
    gs.append((g, [mask(g[i] for i in bits(m)) for m in range(512)]))
orb = Counter()
for t in combinations(V,3):
    for h in combinations(sorted(set(V)-Y),3):
        T,H = mask(t),mask(h)
        orb[min((p[T],p[H]) for _,p in gs)] += 1
raw = []
for K in range(512):
    if K.bit_count() > 2:
        continue
    rem = 511 ^ K
    U = (rem-1) & rem
    while U:
        W = rem ^ U
        C = mask(i for i,(u,v) in enumerate(E) if U>>u&1 and W>>v&1)
        if not (C>>(pid-1)&1):
            raw.append((U,W,2-K.bit_count(),C))
        U = (U-1)&rem
rows = [mask(i for i,(u,w) in enumerate(E) if u==v) for v in V]
cols = [mask(i for i,(w,u) in enumerate(E) if u==v) for v in V]
oh = [M+1+i for i in V]
ih = [M+10+i for i in V]
order = sorted(orb, key=lambda x:(-orb[x],x))
assert len(order)==210 and sum(orb.values())==1680

def formula(T,H,d):
    cs = sorted({C for U,W,b,C in raw if min((T&U).bit_count(),(H&W).bit_count())<=b},
                key=lambda C:(C.bit_count(),C))
    incidence = [0]*M
    for j,C in enumerate(cs):
        for i in bits(C):
            incidence[i] |= 1<<j
    cuts = []
    removed = 0
    for j,C in enumerate(cs):
        if not removed>>j&1:
            cuts.append(C)
            supersets = (1<<len(cs))-1
            for i in bits(C):
                supersets &= incidence[i]
            removed |= supersets
    f = [[pid],[oh[1]],[ih[5]]]
    top = M+18
    tight = {}
    for v in V:
        f.append([oh[v],ih[v]])
        for end,supp,ports,hi,other,protected in (
                (0,rows[v],T,oh[v],ih[v],v==1),
                (1,cols[v],H,ih[v],oh[v],v==5)):
            ls = [i+1 for i in bits(supp)]
            q = 3-(ports>>v&1)
            f.extend(map(list,combinations(ls,len(ls)-q+1)))
            f.extend([-hi,*s] for s in combinations(ls,len(ls)-q))
            f.extend([hi,*(-x for x in s)] for s in combinations(ls,q+1))
            top+=1
            tight[end,v]=top
            f.append([-top,hi])
            if not protected:
                f.append([-top,-other])
            f.extend([-top,*(-x for x in s)] for s in combinations(ls,q+2))
    for g,p in gs:
        if p[T]!=T or p[H]!=H or g==list(V):
            continue
        xs=oh+ih+list(range(1,M+1))
        ys=[oh[g[v]] for v in V]+[ih[g[v]] for v in V]+[E.index((g[u],g[v]))+1 for u,v in E]
        prefix=[]
        for x,y in zip(xs,ys):
            if x!=y:
                f.append(prefix+[-x,y])
                top+=1
                f.append(prefix+[x,y,top])
                f.append(prefix+[-x,-y,top])
                prefix=[-top]
    f.extend([i+1 for i in bits(C)] for C in cuts)
    bad=[0]*M
    for i,(u,v) in enumerate(E):
        if i+1==pid:
            continue
        top+=1
        bad[i]=top
        f.extend([[-top,i+1],[-top,oh[u]],[-top,ih[v]],
                  [-top,tight[0,u],tight[1,v]]])
    # In a minimum-defect solution, deleting a dispensable arc must break
    # either the (3,3) prohibition or the planted heavy requirement.
    # Otherwise its removal preserves all private cuts for other arcs and
    # strictly reduces the defect. This justifies the tight-endpoint clause.
    benc=CardEnc.atmost([x for x in bad if x], bound=d, top_id=top, encoding=1)
    f.extend(benc.clauses)
    top=benc.nv
    wit=[[] for _ in E]
    cache=[]
    A=(1<<M)-1
    with Minisat22(bootstrap_with=f) as probe:
        for C in cuts:
            do=[(r&~C).bit_count()+(T>>v&1) for v,r in enumerate(rows)]
            di=[(r&~C).bit_count()+(H>>v&1) for v,r in enumerate(cols)]
            if min(do+di)<3:
                continue
            for i in bits(C):
                u,v=E[i]
                if i+1==pid or do[1]+(u==1)<4 or di[5]+(v==5)<4:
                    continue
                if any(do[w]+(w==u)==di[w]+(w==v)==3 for w in V):
                    continue
                neg=C^(1<<i)
                ass=[i+1,oh[u],ih[v]]+[-(j+1) for j in bits(neg)]
                ok,implied=probe.propagate(assumptions=ass)
                if not ok:
                    continue
                pos=mask(x-1 for x in set(implied+ass) if 0<x<=M+18)
                minus=mask(-x-1 for x in set(implied+ass) if -M-18<=x<0)
                top+=1
                z=top
                wit[i].append(z)
                f.extend([-z,j+1] for j in bits(pos))
                f.extend([-z,-(j+1)] for j in bits(minus))
                cache.append((i,z,pos,minus))
    for i,(u,v) in enumerate(E):
        if bad[i]:
            f.append([-(i+1),-oh[u],-ih[v],bad[i],*wit[i]])
    # Under a private cut, some other heavy arcs may lose their entire
    # witness domain. Propagate those conditional defects explicitly.
    for i,z,pos,minus in cache:
        allowed=0
        for j,_,p,n in cache:
            if not (p&minus or n&pos):
                allowed |= 1<<j
        for j in bits(A & ~allowed & ~minus & ~(1<<(pid-1))):
            u,v=E[j]
            pre=(1<<j)|(1<<(oh[u]-1))|(1<<(ih[v]-1))
            if not (pre&minus):
                f.append([-z,bad[j],*[-(k+1) for k in bits(pre&~pos)]])
    return f

def verify(m,T,H):
    local=[e for i,e in enumerate(E,1) if i in m]
    arcs=(local+[(9+v,9+u) for u,v in local]+[(u,9+u) for u in bits(T)]
          +[(9+u,u) for u in bits(H)])
    out=[mask(v for a,v in arcs if a==u) for u in range(18)]
    inc=[mask(a for a,v in arcs if v==u) for u in range(18)]
    assert all(min(a.bit_count(),b.bit_count())>=3 and max(a.bit_count(),b.bit_count())>=4
               for a,b in zip(out,inc))
    ds=[mask(s) for j in range(3) for s in combinations(range(18),j)]
    F=(1<<18)-1
    def reach(adj,u,W):
        q=r=1<<u
        while q:
            b=q&-q
            q^=b
            n=adj[b.bit_length()-1]&W&~r
            r|=n
            q|=n
        return r
    connected=0
    for s in ds:
        W=F^s
        u=(W&-W).bit_length()-1
        connected+=reach(out,u,W)==reach(inc,u,W)==W
    bad=[]
    for u,v in arcs:
        out[u]^=1<<v
        if all(reach(out,u,F^s)>>v&1 for s in ds if not s&((1<<u)|(1<<v))):
            bad.append((u,v))
        out[u]^=1<<v
    return connected,len(arcs),out,bad

try:
    with Solver(name='cadical195'):
        pass
    backend='cadical195'
except Exception:
    backend='g4'
upper=10
def run(T,H,d,budget,engine):
    global upper
    f=formula(T,H,d)
    with Solver(name=engine,bootstrap_with=f) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans:
            ck,na,out,bad=verify(set(s.get_model()),T,H)
            print("SAT",d,T,H,"connectivity",ck,"arcs",na,"masks",out,
                  "dispensable",bad,flush=True)
            assert ck==172 and len(bad)<=2*d
            upper=min(upper,len(bad))
        return ans

for T,H in [(7,26)]+[p for p in order if p!=(7,26)]:
    if monotonic()-start>38:
        break
    if run(T,H,4,12000,backend):
        break
counts=Counter()
remaining=[]
for j,(T,H) in enumerate(order):
    if monotonic()-start>255:
        remaining.extend(order[j:])
        break
    ans=run(T,H,3,20000,'g4')
    counts[str(ans)]+=1
    if ans is None:
        remaining.append((T,H))
    if ans:
        break
    if (j+1)%35==0:
        print("budget 3",j+1,dict(counts),"seconds",round(monotonic()-start,1),flush=True)
print("budget 3",dict(counts),"unfinished (T,H)",remaining,
      "unfinished weight",sum(orb[p] for p in remaining),
      "full verified upper",upper,"seconds",round(monotonic()-start,1),flush=True)
```
