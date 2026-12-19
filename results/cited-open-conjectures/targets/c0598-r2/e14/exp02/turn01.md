```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="p6_degree6_", dir="."))
lib = r'''
from itertools import combinations
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def ext(q,m):
    n=len(q)
    return tuple(x|(((m>>i)&1)<<n) for i,x in enumerate(q))+(m,)
def canon(q):
    def refine(p):
        while True:
            new=[]
            for cell in p:
                dic={}
                for v in bits(cell):
                    key=tuple((q[v]&s).bit_count() for s in p)
                    dic[key]=dic.get(key,0)|(1<<v)
                new.extend(dic[k] for k in sorted(dic))
            if len(new)==len(p): return new
            p=new
    def rec(p):
        p=refine(p)
        blk=min((s for s in p if s&(s-1)),key=int.bit_count,default=0)
        if not blk:
            vs=[s.bit_length()-1 for s in p]
            return tuple(sum(1<<j for j,u in enumerate(vs) if (q[v]>>u)&1) for v in vs)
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
        if not left: return True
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
    # Robber confined to q. The cop can also use one portal with this footprint.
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
'''
(work/"lib.py").write_text(lib)
exec(lib)
import networkx as nx, pickle, collections
atlas=collections.defaultdict(list)
for G in nx.graph_atlas_g():
    q=tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
    atlas[len(G)].append(q)
eight=set()
for q in atlas[7]:
    for m in range(256):
        d=m.bit_count()
        if all(x.bit_count()+((m>>i)&1)>=d for i,x in enumerate(q)):
            eight.add(canon(ext(q,m)))
atlas[8]=sorted(eight)
assert len(eight)==12346
D=[q for q in atlas[8] if max(map(int.bit_count,q))<=6 and not p6(q)
   and any(nondism(q,c) for c in comps(q))]
pickle.dump(D,open(work/"D.pkl","wb"))
print("work",work,"eligible 8-vertex cores by component sizes",
      sorted(collections.Counter(tuple(sorted(c.bit_count() for c in comps(q))) for q in D).items()),flush=True)
for n in range(4,9):
    C=[q for q in atlas[n] if max(map(int.bit_count,q))<=6 and
       list(comps(q))==[(1<<n)-1] and not p6(q) and nondism(q,(1<<n)-1)]
    any5=any6=legal=lose=0
    for q in C:
        sizes=[]
        for m in range(1,1<<n):
            if m.bit_count()>6: continue
            if p6(ext(ext(q,m),1<<n)): continue
            legal+=1
            if not mobilewin(q,m): sizes.append(m.bit_count()); lose+=1
        any5+=any(s<=5 for s in sizes); any6+=bool(sizes)
    print("order, connected resistant cores, legal nonempty portals, robber-surviving portals, cores admitting size<=5/6:",
          n,len(C),legal,lose,any5,any6,flush=True)
```
