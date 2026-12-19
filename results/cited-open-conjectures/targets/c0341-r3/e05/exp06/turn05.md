```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

def faces(rot):
    seen=set(); ans=[]
    for u in sorted(rot):
        for v in rot[u]:
            if (u,v) in seen: continue
            a,b=u,v; f=[]
            while (a,b) not in seen:
                seen.add((a,b)); f.append(a)
                ns=rot[b]; a,b=b,ns[(ns.index(a)+1)%len(ns)]
            assert (a,b)==(u,v)
            t=f.index(min(f)); ans.append(tuple(f[t:]+f[:t]))
    return sorted(ans)

def reference():
    G=nx.icosahedral_graph()
    E=sorted(tuple(sorted(e)) for e in G.edges())
    L=(2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
    inc={2,5,6,12,14,15,17,24,29}
    H={5,7,8,10,11,17,18,20,21,22,24,25,26,27,28,29}
    ok,em=nx.check_planarity(G); assert ok
    pos=set(range(12))-{0,3}
    rot={v:list(em.neighbors_cw_order(v)) for v in G}; nxt=12
    for i,(u,v) in enumerate(E):
        m=L[i]+2*(i in inc)-1
        ins=list(range(nxt,nxt+m)); nxt+=m
        if i in H: pos.update(ins)
        if not ins: continue
        p=[u]+ins+[v]
        rot[u][rot[u].index(v)]=p[1]
        rot[v][rot[v].index(u)]=p[-2]
        for j in range(1,len(p)-1): rot[p[j]]=[p[j-1],p[j+1]]
    assert len(pos)==30
    return [('support',{v:[u for u in rot[v] if u in pos] for v in pos}),('full',rot)]

def openings(rot):
    F=faces(rot)
    loc={(u,f[(i+1)%len(f)]):(j,i) for j,f in enumerate(F) for i,u in enumerate(f)}
    for u,v in sorted(loc):
        if u>=v: continue
        j,i=loc[u,v]; h,t=loc[v,u]; f,g=F[j],F[h]
        if h==j or len(f)!=9 or len(g)!=9 or len(set(f)&set(g))!=2: continue
        a,b=f[i:]+f[:i],g[t:]+g[:t]
        rim=(v,)+a[2:]+(u,)+b[2:]
        lab=rim+tuple(sorted(set(rot)-set(rim))); ix={x:i for i,x in enumerate(lab)}
        E=tuple(sorted(tuple(sorted((ix[x],ix[y]))) for x,y in loc if x<y and (x,y)!=(u,v)))
        yield (u,v),lab,E

# One reversed step and fifteen forward steps wrap twice around C7.
# Every 8-step subwalk has displacement 6 or 8, so all eight diameters
# are proper as well. Test which of these explicit rim words extend.
Q=[sum(1<<((i+j)%7) for j in (0,2,4)) for i in range(7)]
def defect(h):
    x=0; word=[]
    for i in range(16):
        word.append(Q[x]); x=(x+(-1 if i==h else 1))%7
    assert x==0 and all(not word[i]&word[(i+1)%16] and not word[i]&word[(i+8)%16] for i in range(16))
    return word
words=[defect(h) for h in range(16)]

def test(lab,E):
    N=len(lab); X=lambda v,c:7*v+c+1
    C=[]
    for v in range(N):
        for omit in combinations(range(7),2):
            C.append([X(v,j) for j in range(7) if j not in omit])
        for js in combinations(range(7),4): C.append([-X(v,j) for j in js])
    for u,v in E:
        for c in range(7): C.append([-X(u,c),-X(v,c)])
    flags=[7*N+i+1 for i in range(8)]
    for i,flag in enumerate(flags):
        for c in range(7): C.append([-flag,-X(i,c),-X(i+8,c)])
    with Solver(name='g4',bootstrap_with=C) as sat:
        def solve(boundary,diam):
            asm=[X(i,c) for i,b in enumerate(boundary) for c in range(7) if b>>c&1]
            if not sat.solve(assumptions=asm+[flags[i] for i in diam]): return None
            m=set(sat.get_model())
            w=tuple(sum(1<<c for c in range(7) if X(v,c) in m) for v in range(N))
            assert all(b.bit_count()==3 for b in w) and all(not w[u]&w[v] for u,v in E)
            assert all(not w[i]&w[i+8] for i in diam) and w[:len(boundary)]==tuple(boundary)
            return w
        hits=[]; witness=None
        for h,word in enumerate(words):
            w=solve(word,range(8))
            if w is not None:
                hits.append(h)
                if witness is None: witness=w
        if witness is None:
            witness=solve(Q[:2],range(8))
        if witness is not None: return hits,witness,tuple(range(8))
        good=tuple(i for i in range(8) if solve(Q[:2],[i]) is not None)
        return hits,None,good

for name,rot in reference():
    stats=Counter(); intersection=set(range(16)); first=True
    for edge,lab,E in openings(rot):
        hits,w,good=test(lab,E)
        stats['openings']+=1; stats['one-defect word extends']+=bool(hits)
        stats['simultaneous disjointness on all eight diameters']+=(w is not None)
        stats['compatible single diameters']+=len(good)
        intersection &= set(hits)
        print(name,edge,"defect positions",hits,"all-diameter witness",w is not None,
              "failed single diameters",sorted(set(range(8))-set(good)),flush=True)
        if first and w is not None:
            print("example certificate (original vertex: 7-bit mask):",sorted(zip(lab,w)),flush=True)
            first=False
    print(name,dict(stats),"defect positions common in these rim indexings",sorted(intersection),flush=True)
```
