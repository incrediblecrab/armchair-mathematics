```python
from itertools import combinations as cb, permutations
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
from time import monotonic

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def mask(xs): return sum(1<<i for i in xs)
def union(xs): return reduce(or_,xs,0)

def experiment(seed,cap,seconds):
    # Subgame of the same trace fixed point: all cop positions are triangles.
    # No safe robber trace in this subgame has a missing label. Thus it can
    # use exact robber moves, even with no bound on a completion's alphabet.
    start=monotonic()
    T=[mask(c) for c in cb(bits(union(seed)),3)]
    idx={t:i for i,t in enumerate(T)}
    n=len(T); V=(1<<n)-1
    N=[mask(j for j,t in enumerate(T) if not t&s) for s in T]
    CM=[v|1<<i for i,v in enumerate(N)]
    safe=[V^v for v in CM]
    triangles=[]
    for i,ni in enumerate(N):
        for j in bits(ni&~((1<<(i+1))-1)):
            for k in bits(ni&N[j]&~((1<<(j+1))-1)):
                triangles.append(((1<<i)|(1<<j)|(1<<k),safe[i]&safe[j]&safe[k]))
    root=mask(idx[t] for t in seed)
    def hasp6(A):
        def step(last,avail,d):
            nxt=N[last]&avail
            if d==5: return bool(nxt)
            child=avail&~CM[last]
            return any(step(j,child&~(1<<j),d+1) for j in bits(nxt))
        return any(step(i,A&~(1<<i),1) for i in bits(A))
    assert not hasp6(root)
    def legal(A,j,tri):
        if cap==3 and any(not c&~N[j] for c,v in tri): return False
        return not hasp6(A|(1<<j))

    def fixed(tri,allow):
        cs=[tuple(bits(c)) for c,v in tri]
        near=[[j for j,D in enumerate(cs)
               if any(all(CM[a]>>b&1 for a,b in zip(C,p)) for p in permutations(D))]
              for C in cs]
        F=[v&allow for c,v in tri]
        history=[]
        while True:
            history.append((sum(x.bit_count() for x in F),sum(bool(x) for x in F)))
            if not all(F): return F,history
            expand=[union(CM[j] for j in bits(x)) for x in F]
            G=F.copy()
            for i,L in enumerate(near):
                for j in L: G[i]&=expand[j]
            if G==F:return F,history
            F=G

    # Break only the transversals of the first three ordered, disjoint
    # anchors, by independently permuting their three labels.
    if len(seed) in (3,4) and all(not x&y for x,y in cb(seed,2)):
        root|=1<<idx[union(t&-t for t in seed[:3])]
    stack=[(root,V)]; hist=Counter(); depths=Counter(); example=None
    while stack and monotonic()-start<seconds:
        A,allow=stack.pop(); depths[A.bit_count()]+=1
        tri=[(c,v) for c,v in triangles if not c&~A]
        assert tri
        req=sorted({v&allow for c,v in tri if not v&A},key=lambda x:(x.bit_count(),x))
        cand=None
        if req:
            for v in req:
                for j in bits(v):
                    if not legal(A,j,tri): allow&=~(1<<j)
                w=v&allow
                if cand is None or w.bit_count()<cand.bit_count(): cand=w
                if not cand: break
            if not cand: hist["initial fiber prunes"]+=1; continue
        else:
            hist["all occupied triangles have safe starts"]+=1
            F,h=fixed(tri,A)
            if all(F):
                example=([T[j] for j in bits(A)],len(tri),h)
                break
            # Find a full-trace blocker by admitting individually legal
            # triples. Failure here also excludes all larger alphabets.
            for j in bits(allow&~A):
                if not legal(A,j,tri): allow&=~(1<<j)
            F,_=fixed(tri,allow)
            if not all(F): hist["dynamic prunes"]+=1;continue
            cand=allow&~A
            for j in list(bits(cand)):
                if not all(fixed(tri,allow&~(cand^(1<<j)))[0]): cand^=1<<j
            assert cand and not all(fixed(tri,allow&~cand)[0])
        hist["branches"]+=1
        children=[]
        for j in bits(cand):
            children.append((A|1<<j,allow))
            allow&=~(1<<j)
        stack.extend(children[::-1])
    print("seed",seed,"clique cap",cap,"root classification",
          "triangle-only evasion" if example else ("OPEN" if stack else "EXCLUDED"),
          "nodes by order",sorted(depths.items()),"events",dict(hist),
          "open",len(stack),"example (triple masks, cop triangles, fixed point)",example,
          "seconds",round(monotonic()-start,2),flush=True)

experiment((7,56,448,3584),None,85)
experiment((7,56,448),3,10)
# Repeat on the large-alphabet residual-cycle seeds with an actual cop
# triangle adjoined: its third cop must be disjoint from both edge ends.
for S in [(592,1408,145,1090,644,1048,224,1792),
          (1153,336,146,1092,392,1552,224,1792),
          (1153,592,146,1092,896,1048,224,1792),
          (2305,1184,290,2180,1288,2096,448,3584)]:
    u=union(S).bit_length()
    experiment(S+(7<<u,),3,25)
```
