```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic

start = monotonic()
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def mask(it): return sum(1<<i for i in it)
def U(n): return (1<<(1<<n))-1
@lru_cache(None)
def col(n,i):
    d=1<<i
    return (((1<<d)-1)<<d)*(U(n)//((1<<(2*d))-1))
@lru_cache(70000)
def cube(n,s,x):
    z=U(n)
    for i in bits(s):
        if x>>i&1: z &= col(n,i)
        else: z &= ~col(n,i)
    return z
E=list(comb(range(6),2)); F=list(comb(range(4),2))
def permute(m,edges,p):
    return mask(edges.index(tuple(sorted((p[i],p[j])))) for h in bits(m) for i,j in [edges[h]])
per4=list(permutations(range(4)))
shapes=[b for b in range(64) if all(permute(b,F,p)>=b for p in per4)]
def graph(a,b,w):
    g=[0]*12
    def add(i,j): g[i]|=1<<j; g[j]|=1<<i
    for i,j in product(range(2),range(2,6)): add(i,j)
    if a: add(0,1)
    for h in bits(b): i,j=F[h]; add(2+i,2+j)
    for i in range(6): add(i,6+i)
    for h in bits(w): i,j=E[h]; add(6+i,6+j)
    return g

rule=[defaultdict(set) for _ in range(7)]
one=defaultdict(set)
two=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    ed={tuple(sorted(t)) for t in zip(p,p[1:])}
    m=mask(E.index(t) for t in ed)
    for q in range(7):
        v=mask(i for i,(s,t) in enumerate(E) if s>=q)
        rule[q][m&~v].add(m&v)
    for k in (4,5):
        h=mask(i for i,e in enumerate(comb(range(k),2)) if e in ed)
        x=mask(i for i in range(k) if (i,k) in ed)
        if k==5: one[h].add(x)
        else:
            y=mask(i for i in range(k) if (i,5) in ed)
            two[int((4,5) in ed)][h][x].add(y)

def seeds(a,b):
    g=graph(a,b,0); z=U(15)
    for t in comb(range(12),6):
        q=sum(v<6 for v in t)
        h=mask(i for i,(u,v) in enumerate(E) if g[t[u]]>>t[v]&1)
        var={i:E.index((t[u]-6,t[v]-6)) for i,(u,v) in enumerate(E) if u>=q}
        s=mask(var.values())
        for x in rule[q].get(h,()):
            z &= ~cube(15,s,mask(var[i] for i in bits(x)))
    group=[(sw,1-sw)+tuple(i+2 for i in p) for sw in (0,1) for p in per4 if permute(b,F,p)==b]
    left=set(bits(z))
    while left:
        w=min(left)
        left-=set(permute(w,E,p) for p in group)
        yield w

def subsets(k):
    out=[]
    for t in comb(range(12),k):
        lift=[mask(t[i] for i in bits(m)) for m in range(1<<k)]
        pairs=[(i,1<<j) for i,j in comb(t,2)]
        out.append((pairs,lift))
    return out
s4=subsets(4); s5=subsets(5)
def pattern(g,pairs): return mask(i for i,(u,v) in enumerate(pairs) if g[u]&v)
def legal(g):
    z=U(12)^cube(12,63,0)
    for pairs,l in s5:
        for y in one.get(pattern(g,pairs),()): z &= ~cube(12,l[-1],l[y])
    return z
@lru_cache(None)
def matches(s,x): return tuple(i for i in range(64) if i&s==x)
def relation(g,z,status,patterns):
    # Relation rows are indexed by full 12-bit types. Four old vertices
    # and the two new ones suffice to test every additional obstruction.
    dlo=[{} for _ in range(64)]
    for h,l in patterns:
        s=l[-1]; lo=s&63; hi=s>>6
        for x,ys in two[status].get(h,{}).items():
            forbid=0
            for y in ys: forbid |= cube(12,s,l[y])
            forbid &= z
            if not forbid: continue
            v=l[x]; key=(hi,v>>6)
            for q in matches(lo,v&63):
                d=dlo[q]; d[key]=d.get(key,0)|forbid
    out=[0]*4096
    for q,d in enumerate(dlo):
        bad=[0]*64
        for (s,v),forbid in d.items():
            for j in matches(s,v): bad[j]|=forbid
        for j,f in enumerate(bad):
            x=q+64*j
            if z>>x&1: out[x]=z&~f
    return out

oldsets=[(t,mask(t)) for k in range(1,6) for t in comb(range(12),k)]
def constraints(g,z):
    # "fixed" sets must have a witness; "extra" rules are activated if
    # T together with one actual new vertex x dominates all old vertices.
    fixed=[]; extra=[]
    for t,s in oldsets:
        k=len(t); cover=s
        for i in t: cover|=g[i]
        gap=4095^cover
        if gap and k==5: continue
        comps=[]; rem=s
        while rem:
            todo=rem&-rem; h=0
            while todo:
                h|=todo; nbr=0
                for i in bits(todo): nbr|=s&~g[i]
                todo=nbr&~h
            comps.append(h); rem &= ~h
        W=z & cube(12,s,0)
        if not gap and (k<=3 or len(comps)>1):
            if not W: return s,None,None
            fixed.append((s,W))
        if k==5: continue
        trigger=z & cube(12,gap,gap)
        if k>=3 and trigger:
            allowed=0
            for c in comps: allowed |= cube(12,c,c)
            trigger &= allowed
        if trigger: extra.append((s,trigger,W))
    return 0,fixed,extra

def filter_z(z,fixed,extra,adj,non):
    both=[a|b for a,b in zip(adj,non)]
    hist=[z.bit_count()]
    while True:
        old=z
        for s,W in fixed:
            W &= z
            if not W: return z,('fixed-witness',s),hist
            for x in bits(z):
                if not both[x]&W: z^=1<<x
        for s,trigger,W in extra:
            W &= z
            if not W: z &= ~trigger
            else:
                for x in bits(z&trigger):
                    if not non[x]&W: z^=1<<x
        if old==z: return z,None,hist
        hist.append(z.bit_count())

def game(g,z,adj):
    full=4095|(z<<12)
    near=[m|1<<i for i,m in enumerate(g)]
    rows=[m|((z&col(12,i))<<12) for i,m in enumerate(near)]+[0]*4096
    for x in bits(z): rows[12+x]=x|((adj[x]&z)<<12)
    @lru_cache(None)
    def N(t):
        y=0
        for i in bits(t):
            y |= rows[i]
            if y==full: break
        return y
    C=list(cwr(range(12),3)); idx={p:j for j,p in enumerate(C)}
    T=[]
    for i,j,k in C:
        s=(1<<i)|(1<<j)|(1<<k)
        T.append((4095&~(near[i]|near[j]|near[k]))|((z&cube(12,s,0))<<12))
    ci=[idx[0,1,i] for i in range(2,6)]
    di=[idx[a,i,j] for a in (0,1) for i,j in comb(range(2,6),2)]
    rev=full
    for c in ci: rev &= N(T[c])
    fwd=full
    for d in di: fwd &= N(T[d]&rev)
    root=[T[c]&fwd for c in ci]
    if 0 in root: return 'switch',C[ci[root.index(0)]],2
    nbs=[tuple(bits(m)) for m in near]
    nxt=[tuple(sorted({idx[tuple(sorted(q))] for q in product(nbs[i],nbs[j],nbs[k])},
                      key=lambda d:T[d].bit_count())) for i,j,k in C]
    depth=0
    while True:
        if 0 in T: return 'named',C[T.index(0)],depth
        reach=[N(x) for x in T]; out=[]
        for j,x in enumerate(T):
            for d in nxt[j]:
                x &= reach[d]
                if not x: break
            out.append(x)
        if out==T: return 'open',tuple(x.bit_count() for x in (T[c] for c in ci)),depth
        T=out; depth+=1

counts=Counter(); examples={}; surviving=[]; unfinished=False
for a,b in product(range(2),shapes):
    group=Counter(); ss=[]
    for w in seeds(a,b):
        if monotonic()-start>263:
            print("FIRST UNPROCESSED",a,b,w,flush=True); unfinished=True; break
        g=graph(a,b,w); z=legal(g)
        cut,fixed,extra=constraints(g,z)
        if cut: outcome,detail='base',tuple(bits(cut))
        else:
            pats=[(pattern(g,p),l) for p,l in s4]
            adj=relation(g,z,1,pats); non=relation(g,z,0,pats)
            zz,err,hist=filter_z(z,fixed,extra,adj,non)
            if err: outcome,detail='minimum', (tuple(bits(err[1])),hist)
            else:
                outcome,v,d=game(g,zz,adj)
                detail=(v,d,hist)
                if outcome=='open': ss.append(w); surviving.append((a,b,w))
        examples.setdefault(outcome,((a,b,w),detail))
        group[outcome]+=1; counts[outcome]+=1
    print("shape",a,b,dict(group),"unresolved private masks",ss,flush=True)
    if unfinished: break
print("total",dict(counts),"seconds",round(monotonic()-start,1),"complete",not unfinished)
print("first certificate of each kind",examples)
```
