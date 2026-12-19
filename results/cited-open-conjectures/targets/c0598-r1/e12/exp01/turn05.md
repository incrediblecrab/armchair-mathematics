```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def seed(m):
    E=[(i,i+1) for i in range(6)]+[(j,i+7) for i in range(5) for j in (i,6)]
    E += [e for k,e in enumerate(combinations(range(7,12),2)) if m>>k&1]
    g=[0]*12
    for i,j in E:
        g[i]|=1<<j
        g[j]|=1<<i
    return tuple(g)

def extend(g,t):
    return tuple(a|((t>>i&1)<<len(g)) for i,a in enumerate(g))+(t,)

states=[(tuple(range(5)),6)]+[(tuple(j for j in range(6) if j!=i),7+i) for i in range(5)]
def minimal_moves(g):
    N=[t|1<<i for i,t in enumerate(g)]
    out={}
    for C,r in states:
        for D in product(*(tuple(bits(N[c])) for c in C)):
            esc=N[r];s=0
            for v in D:
                esc &= ~N[v]
                s |= 1<<v
            if not esc:out.setdefault((r,s),(C,D))
    return out

def allpaths(g):
    f=(1<<len(g))-1
    def visit(p,v,available):
        if len(p)==8:
            if p[0]<p[-1]:yield p
        else:
            for w in bits(g[v]&available):
                yield from visit(p+(w,),w,available&~(g[v]|(1<<w)))
    for v in range(len(g)):
        yield from visit((v,),v,f^(1<<v))

def pos(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
one={}; two={}
for p in permutations(range(8)):
    if p[0]>p[-1]:continue
    c=sum(1<<pos(i,j) for i,j in zip(p,p[1:]))
    one.setdefault(c%2**21,set()).add(c>>21)
    two.setdefault(c%2**15,{}).setdefault((c>>15)&63,[set(),set()])[c>>27].add((c>>21)&63)

@lru_cache(None)
def layout(k):
    V=tuple(combinations(range(12),k))
    return V,np.asarray(V)
def codes(g,k):
    V,X=layout(k); G=np.asarray(g); c=np.zeros(len(V),dtype=np.int32)
    for b in range(1,k):
        for a in range(b):
            c |= (((G[X[:,b]]>>X[:,a])&1)<<pos(a,b)).astype(np.int32)
    return zip(V,map(int,c))
@lru_cache(None)
def lift(V):
    t=[0]
    for v in V:t += [a|1<<v for a in t]
    return t
@lru_cache(None)
def zero(S):
    z=1
    for v in bits(4095^S):z |= z<<(1<<v)
    return z

def direct(m):
    g=seed(m); M=minimal_moves(g);bad=0
    for V,c in codes(g,7):
        if c in one:
            L=lift(V);z=zero(L[-1])
            for a in one[c]:bad |= z<<L[a]
    good=((1<<4096)-1)^bad
    dom={k:good&(zero(k[1]|1<<k[0])<<(1<<k[0])) for k in M}
    ks=[];seen=set()
    for k in sorted(dom,key=lambda k:(dom[k].bit_count(),-k[1].bit_count(),k)):
        v=dom[k]
        if v in seen:continue
        seen.add(v)
        if not any((dom[h]&v)==dom[h] for h in ks):ks.append(k)
    U=0
    for k in ks:U|=dom[k]
    neg={a:[0,0] for a in bits(U)}
    for V,c in codes(g,6):
        cases=two.get(c)
        if not cases:continue
        L=lift(V);z=zero(L[-1])
        cls={t:(z<<L[t])&U for t in cases}
        for t,(q0,q1) in cases.items():
            if not cls[t]:continue
            bad0=bad1=0
            for q in q0:bad0|=cls[q]
            for q in q1:bad1|=cls[q]
            for a in bits(cls[t]):
                neg[a][0]|=bad0
                neg[a][1]|=bad1
    row={a:(U&~(x&y))|(1<<a) for a,(x,y) in neg.items()}
    supports={}
    for k in ks:
        s=0
        for a in bits(dom[k]):s |= row[a]
        supports[k]=s
    best=None
    for k,h in combinations(ks,2):
        if supports[k]&dom[h]:continue
        sz=(dom[k].bit_count(),dom[h].bit_count())
        rank=(sz[0]*sz[1],sum(sz),k,h)
        if best is None or rank<best[0]:best=(rank,k,h)
    live=U;sizes=[]
    while all(live&dom[k] for k in ks):
        survive=live
        for k in ks:
            support=0
            for a in bits(dom[k]&live):support|=row[a]
            survive &= support
        if live==survive:break
        sizes.append((live^survive).bit_count())
        live=survive
    assert any(not (live&dom[k]) for k in ks)
    if best:
        rank,k,h=best
        return sizes,(rank[0],m,k,h,M[k],M[h],tuple(bits(dom[k])),tuple(bits(dom[h])))
    return sizes,None

joint=[5,7,11,15,23,59,71,87,133,135,143,263,391,538,792,794]
cores=[]
for m in joint:
    rounds,core=direct(m)
    print("mask",m,"round deletions (minimal-domain union)",rounds,
          "best direct two-move raw domain sizes",None if core is None else (len(core[-2]),len(core[-1])),flush=True)
    if core and m!=5:cores.append(core)

def path_cover(graphs):
    cov={}
    for i,g in enumerate(graphs):
        for p in allpaths(g):
            cov[p]=cov.get(p,0)|(1<<i)
    uncovered=(1<<len(graphs))-1;ans=[]
    while uncovered:
        p=max(cov,key=lambda p:((cov[p]&uncovered).bit_count(),p))
        hit=cov[p]&uncovered
        assert hit
        for j in bits(hit):
            g=graphs[j]
            assert len(set(p))==8 and all((g[p[i]]>>p[k]&1)==int(k==i+1) for i in range(8) for k in range(i+1,8))
        ans.append((p,tuple(bits(hit))));uncovered^=hit
    return ans

small=[]
for count,m,k,h,move1,move2,A,B in cores:
    if count>50:continue
    g=seed(m)
    assert not(set(A)&set(B))
    cases=list(product(A,B,range(2)))
    cover=path_cover([extend(extend(g,a),b|(e<<12)) for a,b,e in cases])
    small.append((len(cover),count,m,k,h,move1,move2,A,B,cases,cover))
if small:
    _,count,m,k,h,move1,move2,A,B,cases,cover=min(small)
    print("SHORT CERTIFICATE mask, moves (source r, destination support), (labelled cops, destinations):",m,k,move1,h,move2)
    print("A",A,"B",B,"pair count",count)
    g=seed(m)
    for T,(r,s) in ((A,k),(B,h)):
        raw=[a for a in range(4096) if a>>r&1 and not a&s]
        accepted=[a for a in raw if not next(allpaths(extend(g,a)),None)]
        assert tuple(accepted)==T
        failed=[a for a in raw if a not in T]
        cov=path_cover([extend(g,a) for a in failed])
        print("single cases",len(raw),"rejected",len(failed),"covering paths:",[p for p,ids in cov])
    for p,ids in cover:
        print("pair covering path",p,"for", [cases[i] for i in ids])
```
