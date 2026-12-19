```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
import networkx as nx

cases = [
("S`CHG?@?G?_H????_?G?@??c?A??AO??K", {2:[12,13,16,18]}),
("Shc?GC@@G??@?@??_@G????C??G??G??c", {3:[()]}),
("Shc?GC@@G????A??_@_?O??S?C??@???K", {2:[10,14],3:[()]}),
("Shc?GC@@G????A??_@_?O??S?A??I???K", {2:[12,13]}),
("Shc?GC@@G????A??_@_?O??S?@??K???K", {2:[12]}),
("Shc?GC@@G????@??_@O?H??S?G??G???K", {2:[12,15]}),
("Shc?GC@@G??@?@??_@??D??S?@???O??K", {2:[12,13,15,16],3:[()]}),
("Shc?GC@@G??@?@??_?G?P?AO?C??C???K", {2:[10,11,12,13],3:[()]}),
("Shc??G@@_G?D????_?G?@??c?A??AO??K", {2:[12,13,16,18]}),
("Shc??G@@_G?D?_?C??WC???C??O??O??K", {2:[5,6,9,15]}),
("Shc??G@@_G?D?_?C??W@???C??O??O??K", {1:[(5,15),(8,9)],2:[5,8,9,15]}),
("Shc?GC@?GG_c?_?O??W?G??C??O??O??K", {2:[11]})
]

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

def run(code, groups):
    G=nx.from_graph6_bytes(code.encode())
    A=tuple(sum(1<<j for j in G[i]) for i in range(len(G)))
    full=(1<<20)-1
    ports=sum(1<<i for i in G if G.degree(i)<3)
    cap2=sum(1<<i for i in G if G.degree(i)<=1)
    assert len(A)==20 and min(dict(G.degree()).values())>=1
    V=tuple(bits(ports))
    Ulist=[sum(1<<i for i in P) for k in range(1,min(6,len(V))+1)
           for P in combinations(V,k)]
    choices=[0]+[1<<i for i in V]+[(1<<i)|(1<<j) for i,j in combinations(V,2)
                                     if not A[i]&(1<<j)]
    choiceset=set(choices)

    @lru_cache(None)
    def split_planar(x,y,z):
        H=G.copy()
        for r,v in enumerate((x,y,z),20):
            H.add_edge(23,r)
            H.add_edges_from((r,i) for i in bits(v))
        return nx.check_planarity(H)[0]

    @lru_cache(None)
    def contracted(us):
        H=G.copy()
        for j,u in enumerate(us,20):
            H.add_edges_from((j,i) for i in bits(u))
        return nx.check_planarity(H)[0]

    @lru_cache(None)
    def alpha(p):
        if not p: return 0
        z=p&-p
        return max(alpha(p^z),1+alpha((p^z)&~A[z.bit_length()-1]))
    assert alpha(full)==8
    drops={u:8-alpha(full^u) for u in Ulist}
    # Individual edges of a marked leaf must end in the core: every
    # nonmate in S must be at distance >=3. Enforce this also for D.
    @lru_cache(None)
    def domain(D,marked):
        @lru_cache(None)
        def mw(p):
            if not p: return 0
            z=p&-p
            return max(mw(p^z),4+int(bool(z&D))+mw((p^z)&~A[z.bit_length()-1]))
        forbidden=D
        for i in bits(D): forbidden|=A[i]
        good=[]
        for u in Ulist:
            if drops[u] < 1+marked or mw(full^u)>28-marked: continue
            if any(h&u==h for h in good): continue
            C=[c for c in choices if c&~u==0]
            accepted=False
            for ix,x in enumerate(C):
                if marked and (x.bit_count()!=2 or x&forbidden): continue
                # The two opposite centers contribute weight 10. For two
                # leaves the residual limit is 32 (31 if one is marked).
                for iy in range(0 if marked else ix,len(C)):
                    y=C[iy]
                    if x&y&~cap2 or mw(full^(x|y))>32-marked: continue
                    missing=u&~(x|y)
                    if missing.bit_count()>2: continue
                    for z in C[iy:]:
                        if missing&~z or x&y&z or ((x|y)&z&~cap2): continue
                        if mw(full^(x|z))>32-marked or mw(full^(y|z))>32: continue
                        # One leaf plus both opposite centers is also
                        # independent of the residual core.
                        if (mw(full^x)>36-marked or mw(full^y)>36 or
                            mw(full^z)>36): continue
                        if split_planar(*sorted((x,y,z))):
                            accepted=True
                            break
                    if accepted: break
                if accepted: break
            if accepted: good.append(u)
        mw.cache_clear()
        return tuple(sorted(good))

    def alloc(m,D):
        dom=tuple(domain(D,int(i<m)) for i in range(3))
        if not all(dom): return False
        def dfs(i,one,two,us):
            if i==3: return contracted(tuple(sorted(us)))
            for u in dom[i]:
                if i and dom[i]==dom[i-1] and u<us[-1]: continue
                if u&one&~cap2 or u&two: continue
                nxt=us+(u,)
                if i==1 and not contracted(tuple(sorted(nxt))): continue
                if dfs(i+1,one|u,two|(one&u),nxt): return True
            return False
        return dfs(0,0,0,())

    counts=Counter()
    keep=[]
    for m,ds in groups.items():
        for d in ds:
            D=sum(1<<i for i in ((d,) if isinstance(d,int) else d))
            assert D.bit_count()==3-m and not D&ports
            passed=alloc(m,D)
            counts[m,passed]+=1
            if passed: keep.append((m,hex(D)))
    for f in (split_planar,contracted,domain,alpha): f.cache_clear()
    return counts,keep

start=monotonic()
tot=Counter()
for code,groups in cases:
    c,keep=run(code,groups)
    tot.update(c)
    print(code,sorted(c.items()),"keep",keep,"elapsed",round(monotonic()-start,1),flush=True)
print("totals (matching size, passed exact single-claw tests and joint union screen):",
      sorted(tot.items()),flush=True)
```
