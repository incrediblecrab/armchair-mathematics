```python
from pathlib import Path
import tempfile, pickle, collections, time
from itertools import combinations
import networkx as nx

work=Path(tempfile.mkdtemp(prefix="p6_d6_fixed_",dir="."))
print("workspace",work,flush=True)
lib=r'''
from itertools import combinations
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def ext(q,m):
    assert not (m>>len(q))
    return tuple(x|(((m>>i)&1)<<len(q)) for i,x in enumerate(q))+(m,)
def canon(q):
    def rec(p):
        while True:
            new=[]
            for cell in p:
                dic={}
                for v in bits(cell):
                    key=tuple((q[v]&s).bit_count() for s in p)
                    dic[key]=dic.get(key,0)|(1<<v)
                new.extend(dic[k] for k in sorted(dic))
            if len(new)==len(p): break
            p=new
        blk=min((s for s in p if s&(s-1)),key=int.bit_count,default=0)
        if not blk:
            vs=[s.bit_length()-1 for s in p]
            return tuple(sum(1<<j for j,u in enumerate(vs) if q[v]&(1<<u)) for v in vs)
        i=p.index(blk); reps=[]; best=None
        for v in bits(blk):
            if any(not ((q[v]^q[u])&~((1<<v)|(1<<u))) for u in reps): continue
            reps.append(v); b=1<<v
            k=rec(p[:i]+[b,blk^b]+p[i+1:])
            if best is None or k<best: best=k
        return best
    return rec([(1<<len(q))-1])
def comps(q):
    rem=(1<<len(q))-1
    while rem:
        f=rem&-rem; c=f
        while f:
            a=0
            for i in bits(f): a|=q[i]
            f=a&~c; c|=f
        yield c
        rem^=c
def p6(q):
    def visit(v,avail,left):
        m=q[v]&avail
        return bool(m) if left==1 else any(visit(u,avail&~q[v],left-1) for u in bits(m))
    full=(1<<len(q))-1
    return any(visit(i,full^(1<<i),5) for i in range(len(q)))
def nondism(q,c):
    while c&(c-1):
        for v in bits(c):
            n=(q[v]|1<<v)&c
            if any(not(n&~(q[u]|1<<u)) for u in bits(n^(1<<v))):
                c^=1<<v
                break
        else: return True
    return False
def mobilewin(q,access):
    n=len(q); full=(1<<n)-1
    moves=ext(q,access)
    moves=[m|1<<i for i,m in enumerate(moves)]
    rob=[m&full for m in moves[:n]]
    W=[m&full for m in moves]
    while W[n]!=full:
        forced=[sum(1<<r for r,z in enumerate(rob) if not(z&~w)) for w in W]
        V=W[:]
        for i,m in enumerate(moves):
            for j in bits(m): V[i]|=forced[j]
        if V==W: return False
        W=V
    return True
def induced(q,s):
    seq=list(bits(s))
    return tuple(sum(1<<j for j,u in enumerate(seq) if q[v]&(1<<u)) for v in seq)
from functools import lru_cache
@lru_cache(None)
def badmatches(n,S,T):
    return sum(1<<m for m in range(1<<n) if m&S==T)
def legal(q):
    # q is P6-free. Ban P6 in q + a portal + a leaf attached to the portal.
    n=len(q); allow=(1<<(1<<n))-1
    for vs in combinations(range(n),4):
        S=sum(1<<v for v in vs)
        deg=[(q[v]&S).bit_count() for v in vs]
        if sorted(deg)==[1,1,2,2]:
            for v,d in zip(vs,deg):
                if d==1: allow &= ~badmatches(n,S,1<<v)
    for vs in combinations(range(n),5):
        S=sum(1<<v for v in vs)
        deg=[(q[v]&S).bit_count() for v in vs]
        if sorted(deg)!=[1,1,1,1,2]: continue
        i=vs[deg.index(2)]; ends=q[i]&S
        pair=S&~(ends|1<<i)
        for u in bits(ends):
            for v in bits(pair): allow &= ~badmatches(n,S,(1<<u)|(1<<v))
    return list(bits(allow))
'''
(work/"lib.py").write_text(lib)
exec(lib)
atlas=collections.defaultdict(list)
for G in nx.graph_atlas_g():
    q=tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
    atlas[len(G)].append(q)
eight=set()
for q in atlas[7]:
    for m in range(1<<7):  # seven old vertices, not eight
        d=m.bit_count()
        if all(x.bit_count()+((m>>i)&1)>=d for i,x in enumerate(q)):
            eight.add(canon(ext(q,m)))
atlas[8]=sorted(eight)
assert len(eight)==12346
D=[q for q in atlas[8] if max(map(int.bit_count,q))<=6 and not p6(q)
   and any(nondism(q,c) for c in comps(q))]
pickle.dump(D,open(work/"D.pkl","wb"))
print("D by component orders",sorted(collections.Counter(tuple(sorted(c.bit_count() for c in comps(q))) for q in D).items()),flush=True)
loss={}
for n in range(4,9):
    C=[q for q in atlas[n] if max(map(int.bit_count,q))<=6 and
       list(comps(q))==[(1<<n)-1] and not p6(q) and nondism(q,(1<<n)-1)]
    any5=any6=cnt=lose=0
    for i,q in enumerate(C):
        portals=[m for m in legal(q) if 0<m.bit_count()<=6]
        if i<3:
            assert portals==[m for m in range(1,1<<n) if m.bit_count()<=6 and not p6(ext(ext(q,m),1<<n))]
        bad=[m for m in portals if not mobilewin(q,m)]
        loss[q]=bad
        cnt+=len(portals); lose+=len(bad)
        any5+=any(m.bit_count()<=5 for m in bad); any6+=bool(bad)
    print("order,#cores,#legal,#losing,#cores admitting losing <=5,<=6:",n,len(C),cnt,lose,any5,any6,flush=True)
pickle.dump(loss,open(work/"loss.pkl","wb"))
```
