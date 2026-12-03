```python
from itertools import combinations as C, permutations
from collections import defaultdict
from functools import lru_cache
from pysat.solvers import Minisat22

# A singleton robber only needs an off-color DOUBLETON neighbor to evade
# on K5: cops can vacate a pair not containing its color. Thus try to
# dispense with the 519 (tripleton) branch entirely. Independently audit
# 515 and the disjoint doubleton edge, with successively weaker premises.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def U(seq):
    x=0
    for v in seq: x|=v
    return x

def add(A,t):
    n=len(A)
    return [q|((t>>i&1)<<n) for i,q in enumerate(A)]+[t]

def cc(A,z):
    out=[]
    while z:
        a=z&-z
        while True:
            b=a|(U(A[i] for i in bits(a))&z)
            if a==b: break
            a=b
        out.append(a); z^=a
    return out

def inner(A,S):
    return sum((A[u]>>v&1)<<j for j,(u,v) in enumerate(C(S,2)))

# Build the one- and two-vertex extension tests by degree and connectivity.
T={h:defaultdict(set) for h in (4,5)}
edges=list(C(range(6),2))
for E in C(edges,5):
    A=[0]*6
    for u,v in E:
        A[u]|=1<<v; A[v]|=1<<u
    if sorted(q.bit_count() for q in A)!=[1,1,2,2,2,2] or len(cc(A,63))!=1:
        continue
    for h in T:
        T[h][inner(A,tuple(range(h)))].add(tuple(A[i]&((1<<h)-1) for i in range(h,6))
            + ((A[4]>>5&1,) if h==4 else ()))

@lru_cache(None)
def projections(n,S):
    left=((1<<n)-1)^sum(1<<v for v in S)
    z=left; allc=1
    while z:
        allc|=1<<z
        z=(z-1)&left
    return [allc<<sum(1<<S[i] for i in bits(t)) for t in range(1<<len(S))]

def bad(a,b,mode):
    if a.bit_count()!=1 or a&b: return False
    return (mode>=1 and b.bit_count()==1) or (mode>=2 and b.bit_count()==2)

def palette(B,mode):
    n=len(B); valid=sum(1<<t for t in range(1,1<<n) if t&31 and
        all(not(t>>i&1) or not(bad(t&31,B[i]&31,mode) or bad(B[i]&31,t&31,mode))
            for i in range(5,n)))
    for S in C(range(n),5):
        for t, in T[5][inner(B,S)]: valid&=~projections(n,S)[t]
    tr=list(bits(valid)); index={t:i for i,t in enumerate(tr)}
    allT=(1<<len(tr))-1
    rel=[[allT for t in tr] for _ in (0,1)]
    for S in C(range(n),4):
        pat=T[4][inner(B,S)]
        if pat:
            g=[sum(1<<index[t] for t in bits(a&valid)) for a in projections(n,S)]
            for a,b,e in pat:
                if g[b]:
                    for i in bits(g[a]): rel[e][i]&=~g[b]
    colors={v:sum(1<<i for i,t in enumerate(tr) if t&31==v) for v in range(1,32)}
    for t,g in colors.items():
        f=U(a for u,a in colors.items() if bad(t,u,mode) or bad(u,t,mode))
        for i in bits(g): rel[1][i]&=~f
    return tr,rel,colors

def witness(B,tr,rel):
    n=len(B); full=(1<<n)-1; allT=(1<<len(tr))-1
    cl=[q|1<<v for v,q in enumerate(B)]
    hit=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
    # Name each premise so its necessity for this terminal argument is visible.
    w=defaultdict(set)
    for u,v in permutations(range(n),2):
        if not B[u]&~cl[v]: w['fold'].add((-1,hit[u]&~hit[v]))
    for i,t in enumerate(tr):
        for v in range(n):
            if not t&~cl[v]: w['fold'].add((i,rel[1][i]&~hit[v]))
            if not B[v]&~t: w['fold'].add((i,rel[0][i]&hit[v]))
    for k in (2,3,4,5):
        for S in C(range(n),k):
            z=sum(1<<v for v in S)
            miss=full&~U(cl[v] for v in S)
            avoid=allT&~U(hit[v] for v in S)
            con=cc(B,z)
            clique=all(B[v]&z==z^(1<<v) for v in S)
            if not miss:
                if k==3: w['dom3'].add((-1,avoid))
                if k==4 and len(con)==1: w['conn4'].add((-1,avoid))
                if k==5 and len(con)==1 and not clique: w['nonclique5'].add((-1,avoid))
                if k==5 and clique:
                    ps=[(v,B[v]&z) for v in bits(full^z) if (B[v]&z).bit_count()==1]
                    if any(a!=b and B[u]>>v&1 for (u,a),(v,b) in C(ps,2)):
                        w['cross5'].add((-1,avoid))
                    for i,t in enumerate(tr):
                        if (t&z).bit_count()==1 and any(t>>u&1 and t&z!=a for u,a in ps):
                            w['cross5'].add((i,avoid))
            if k==5: continue
            for i,t in enumerate(tr):
                if miss&~t: continue
                a=rel[0][i]&avoid
                if k==2: w['dom3'].add((i,a))
                elif all(t&c for c in con):
                    if k==3: w['conn4'].add((i,a))
                    elif not clique or t&z!=z: w['nonclique5'].add((i,a))
                    else:
                        ps=[(v,((B[v]&z)|((t>>v&1)<<n))) for v in bits(full^z)]
                        ps=[(u,a) for u,a in ps if a.bit_count()==1]
                        if any(a!=b and B[u]>>v&1 for (u,a),(v,b) in C(ps,2)):
                            w['cross5'].add((i,a))
    return w,cl,hit

def support(nt,rel,w,flags,sat):
    allT=(1<<nt)-1
    ds=set().union(*(w[f] for f in flags))
    if not sat:
        live=allT
        while True:
            dead=U(1<<i for i,s in ds if i>=0 and not s&live)
            if not live&dead: break
            live&=~dead
        return None if any(i<0 and not s&live for i,s in ds) else live
    with Minisat22() as sl:
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
                sl.add_clause([-i-1,-j-1])
        for i,s in ds:
            if i>=0 and s>>i&1: continue
            sl.add_clause(([-i-1] if i>=0 else [])+[j+1 for j in bits(s)])
        if not sl.solve(): return None
        live=0; todo=allT
        while todo:
            b=todo&-todo
            if sl.solve(assumptions=[b.bit_length()]):
                p=sum(1<<(j-1) for j in sl.get_model() if 0<j<=nt)
                live|=p; todo&=~p
            else: todo^=b
        return live

def solve(B,tr,rel,colors,cl,hit,live,domain,no_singles,pins):
    n=len(B); full=(1<<n)-1; domain=tuple(domain)
    close=[q|(a<<n) for q,a in zip(cl,hit)]
    close.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
    cs=list(C(domain,3)); idx={c:i for i,c in enumerate(cs)}
    moves=[[j for j,d in enumerate(cs) if any(all(cl[v]>>u&1 for u,v in zip(p,c))
            for p in permutations(d))] for c in cs]
    safe=[(full|(live<<n))&~U(close[v] for v in c) for c in cs]
    for c in C(range(5),3):
        if no_singles:
            s=31^sum(1<<v for v in c)
            safe[idx[c]]&=(colors[s]<<n)|sum(1<<v for v in range(5,n) if B[v]&31==s)
    hist=[]
    while True:
        hist.append(sum(x.bit_count() for x in safe))
        if not all(safe): return 'empty opening',cs[safe.index(0)],hist
        if any(not(safe[idx[c]]>>v&1) for c,v in pins): return 'pinned loss',None,hist
        pre={s:U(close[r] for r in bits(s)) for s in set(safe)}
        new=[]
        for i,js in enumerate(moves):
            s=safe[i]
            for j in js: s&=pre[safe[j]]
            new.append(s)
        if new==safe: return 'open',None,hist
        safe=new

D=[31^(1<<i) for i in range(5)]
for i in range(5): D=add(D,1<<i)
flags=('fold','dom3','conn4','nonclique5','cross5')
for name,B,mode in [('off-color edge',add(D,515),1),
                    ('disjoint winners',add(add(D,3),12|1<<10),2)]:
    tr,rel,col=palette(B,mode); w,cl,hit=witness(B,tr,rel)
    n=len(B); pins=[] if mode==1 else [((2,3,4),10),((0,1,4),11)]
    domain=list(range(n)); small=list(range(5))+list(range(10,n))
    def attempt(fs,exact,dom):
        live=support(len(tr),rel,w,fs,exact)
        if live is None: return 'inconsistent',None,[],0
        return (*solve(B,tr,rel,col,cl,hit,live,dom,mode==2,pins),live.bit_count())
    print(name,'bank',B,'palette',len(tr),flush=True)
    for exact in (False,True):
        fs=list(flags)
        out=attempt(fs,exact,domain)
        print('full', 'SAT' if exact else 'unit',out,flush=True)
        if out[0]=='open': continue
        for f in flags:
            reduced=[x for x in fs if x!=f]
            if attempt(reduced,exact,domain)[0]!='open': fs=reduced
        dom=domain[:]
        for u in list(range(5,n)):
            reduced=[x for x in dom if x!=u]
            if attempt(fs,exact,reduced)[0]!='open': dom=reduced
        print('sufficient premises',fs,'cop bank',dom,'result',attempt(fs,exact,dom),flush=True)
        if not exact: break
```
