```python
from itertools import combinations as C, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.solvers import Minisat22

# Audit the four-set premise without assuming either the four- or five-set
# result. Even a disconnected dominating triple wins, so all four core
# vertices, including cut vertices, must have an outside private neighbor.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def union(xs):
    a=0
    for x in xs: a |= x
    return a

def add(A,t):
    n=len(A)
    return [q|((t>>i&1)<<n) for i,q in enumerate(A)]+[t]

def inner(A,S):
    return sum((A[u]>>v&1)<<k for k,(u,v) in enumerate(C(S,2)))

def change(m,p):
    return sum(1<<p[j] for j in bits(m))

# Generate the forbidden tables from all 2^15 labelled six-graphs by
# connectedness and degrees, independently of the path-permutation tables.
E=list(C(range(6),2))
P6=set()
T={h:defaultdict(set) for h in (4,5)}
for seq in C(range(15),5):
    A=[0]*6
    for j in seq:
        u,v=E[j]; A[u]|=1<<v; A[v]|=1<<u
    if sorted(x.bit_count() for x in A)!=[1,1,2,2,2,2]: continue
    r=1
    for _ in range(5): r|=union(A[i] for i in bits(r))
    if r!=63: continue
    P6.add(sum(1<<j for j in seq))
    for h in (4,5):
        T[h][inner(A,range(h))].add(tuple(A[v]&((1<<h)-1) for v in range(h,6))
                                    + ((A[4]>>5&1,) if h==4 else ()))
assert len(P6)==360

@lru_cache(None)
def classes(n,S):
    unused=((1<<n)-1)^sum(1<<v for v in S)
    b=unused; allcopies=1
    while b:
        allcopies|=1<<b
        b=(b-1)&unused
    return [allcopies<<sum(1<<S[j] for j in bits(m)) for m in range(1<<len(S))]

def test(B,allowed,struct=True,parent=None):
    n=len(B); full=(1<<n)-1
    live=sum(1<<t for t in range(1,1<<n) if t&15)
    for S in C(range(n),5):
        g=classes(n,S)
        for t, in T[5][inner(B,S)]: live&=~g[t]
    if parent:
        oldlive=parent[0]; k=n-1
        live &= oldlive|(oldlive<<(1<<k))
    gr=[[v for v in range(4,n) if B[v]&15==1<<d] for d in range(4)]
    if any(inner(B,s) not in allowed for s in product(*gr)): return None
    private={}
    for t in list(bits(live)):
        if (t&15).bit_count()!=1: continue
        d=(t&15).bit_length()-1
        g=gr[:]; g[d]=[n]
        A=add(B,t)
        if any(inner(A,s) not in allowed for s in product(*g)): live^=1<<t
        else: private[t]=d
    tr=list(bits(live)); index={t:i for i,t in enumerate(tr)}
    nt=len(tr); allT=(1<<nt)-1
    rel=[[allT for _ in tr] for _ in (0,1)]
    for S in C(range(n),4):
        pat=T[4][inner(B,S)]
        if pat:
            gs=[sum(1<<index[t] for t in bits(a&live)) for a in classes(n,S)]
            for a,b,e in pat:
                for i in bits(gs[a]): rel[e][i]&=~gs[b]
    for u,v in C(private,2):
        a,b=private[u],private[v]
        if a==b: continue
        g=gr[:]; g[a]=[n]; g[b]=[n+1]
        A=add(add(B,u),v)
        i,j=index[u],index[v]
        for e in (0,1):
            if e: A[n]|=1<<(n+1); A[n+1]|=1<<n
            if any(inner(A,s) not in allowed for s in product(*g)):
                rel[e][i]&=~(1<<j); rel[e][j]&=~(1<<i)
    hit=[sum(1<<i for i,t in enumerate(tr) if t>>v&1) for v in range(n)]
    cl=[q|(1<<v) for v,q in enumerate(B)]
    cs=list(C(range(n),3)); idx={c:i for i,c in enumerate(cs)}
    moves=[{idx[z] for p in product(*(bits(cl[u]) for u in c))
            if (z:=tuple(sorted(p))) in idx} for c in cs]
    closed=[q|(a<<n) for q,a in zip(cl,hit)]
    closed.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(tr,rel[1])))
    safe=[(full|(allT<<n))&~union(closed[v] for v in c) for c in cs]
    if parent:
        _,oldstates,pt=parent
        for c,rtypes in oldstates.items():
            surviving=rtypes[0]
            if rtypes[1]>>pt&1: surviving|=1<<(n-1)
            surviving|=sum(1<<(n+i) for i,t in enumerate(tr)
                           if rtypes[1]>>(t&((1<<(n-1))-1))&1)
            safe[idx[c]]&=surviving
    with Minisat22() as sl:
        if struct:
            for i,t in enumerate(tr):
                for j in bits(((1<<i)-1)&~(rel[0][i]|rel[1][i])):
                    sl.add_clause([-i-1,-j-1])
                req=set()
                for u in range(n):
                    if not t&~cl[u]: req.add(rel[1][i]&~hit[u])
                    if not B[u]&~t: req.add(rel[0][i]&hit[u])
                for a,b in C(range(n),2):
                    if (cl[a]|cl[b]|t)==full:
                        req.add(rel[0][i]&~(hit[a]|hit[b]))
                for z in req:
                    if not z>>i&1: sl.add_clause([-i-1]+[j+1 for j in bits(z)])
            for u,v in permutations(range(n),2):
                if not B[u]&~cl[v]: sl.add_clause([i+1 for i in bits(hit[u]&~hit[v])])
        seen=set()
        while True:
            if not sl.solve(): return None
            support=0; todo=allT
            if not struct: support=allT; todo=0
            while todo:
                b=todo&-todo
                if sl.solve(assumptions=[b.bit_length()]):
                    s=sum(1<<(j-1) for j in sl.get_model() if 0<j<=nt)
                    support|=s; todo&=~s
                else: todo^=b
            safe=[s&(full|(support<<n)) for s in safe]
            while all(safe):
                pre={s:union(closed[r] for r in bits(s)) for s in set(safe)}
                new=[]
                for s,js in zip(safe,moves):
                    for j in js: s&=pre[safe[j]]
                    new.append(s)
                if new==safe: break
                safe=new
            if not all(safe): return None
            req={s>>n for s in safe if not s&full}
            if not struct or req<=seen: break
            for z in req-seen: sl.add_clause([i+1 for i in bits(z)])
            seen|=req
        ret={c:(s&full,sum(1<<tr[i] for i in bits(s>>n))) for c,s in zip(cs,safe)}
        return sum(1<<tr[i] for i in bits(support)),ret

grand=Counter()
for ix,G in enumerate(nx.graph_atlas_g()):
    if len(G)!=4 or not nx.is_connected(G): continue
    D=[sum(1<<j for j in G[i]) for i in range(4)]
    pairs=list(C(range(4),2)); ct=Counter()
    aut=[tuple(a[i] for i in range(4)) for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    perms=[[pairs.index(tuple(sorted((a[u],a[v])))) for u,v in pairs] for a in aut]
    canon=[min(change(m,p) for p in perms) for m in range(64)]
    banks={}; free=set()
    for m in range(64):
        if canon[m]!=m: continue
        ct['orbits']+=1
        B=D[:]
        for d in range(4): B=add(B,1<<d)
        for j,(u,v) in enumerate(pairs):
            if m>>j&1: B[4+u]|=1<<(4+v); B[4+v]|=1<<(4+u)
        if any(inner(B,s) in P6 for s in C(range(8),6)): continue
        banks[m]=B
        free.update(i for i,c in enumerate(canon) if c==m)
    ct['free_orbits']=len(banks); ct['free_labelled']=len(free)
    initial={m for m,B in banks.items() if test(B,free,False) is not None}
    ct['unconditionally_open']=len(initial)
    for m in sorted(initial):
        B=banks[m]
        allowed={j for j in free if canon[j] in initial and
                 (j.bit_count(),canon[j])<=(m.bit_count(),m)}
        q=test(B,allowed)
        if q is None:
            ct['max_closed']+=1; continue
        supp,states=q
        # Test all possible types for the smallest mandatory robber opening.
        covers=[b for a,b in states.values() if not a]
        if not covers:
            print('remaining without forced outside opening',ix,m); continue
        cover=min(covers,key=int.bit_count)
        reps={}
        syms=[a+tuple(4+j for j in a) for a,p in zip(aut,perms) if change(m,p)==m]
        for t in bits(cover): reps.setdefault(min(change(t,p) for p in syms),t)
        openpins=[]
        for t in reps.values():
            ct['child_tests']+=1
            if test(add(B,t),allowed,parent=(supp,states,t)) is not None: openpins.append(t)
        if not openpins: ct['max_closed_by_pin']+=1
        else: print('remaining',ix,m,openpins)
    print(ix,dict(ct),flush=True); grand.update(ct)
print('four-set audit',dict(grand))
```
