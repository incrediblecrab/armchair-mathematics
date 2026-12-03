```python
from functools import cache
from itertools import combinations
from collections import deque
from time import monotonic

# Can every initial triangulation be moved to a chart adapted to a
# collection of compatible tree splits using only strict Ptolemy flips?
# Test one split at a time, never removing a diagonal compatible with it.
def test_routes(N):
    arcs = [(a,b) for a,b in combinations(range(N),2) if 1 < b-a < N-1]
    bit = {t:1<<i for i,t in enumerate(arcs)}
    def cross(t,s):
        a,b=t; c,d=s
        return a<c<b<d or c<a<d<b
    X = [sum(bit[s] for s in arcs if cross(t,s)) for t in arcs]
    @cache
    def triang(a,b):
        if b-a<2:
            return (0,)
        out=[]
        for c in range(a+1,b):
            m=bit.get((a,c),0)|bit.get((c,b),0)
            out.extend(m|l|r for l in triang(a,c) for r in triang(c,b))
        return tuple(out)
    Ts=triang(0,N-1)
    idx={t:i for i,t in enumerate(Ts)}
    assert len(idx)==len(Ts)

    # In the reverse search the current triangulation loses k and gains l.
    # Record this compactly as (next state, removed diagonal, added diagonal).
    from array import array
    nxt=array('I'); old=array('B'); new=array('B')
    n=N-3
    for t in Ts:
        for i,x in enumerate(X):
            h=x&t
            if h and not h&(h-1):
                nxt.append(idx[t^h^(1<<i)])
                old.append(h.bit_length()-1)
                new.append(i)
    assert len(nxt)==n*len(Ts)

    # A cyclic split cuts the boundary gaps just after its two named vertices.
    # On a quartet, incompatible strict preferences must never be supplied by
    # two compatible splits: that would allow a positive sum to cancel a shear.
    for a,b,c,d in combinations(range(N),4):
        plus=minus=0
        for i,(l,r) in enumerate(arcs):
            A,B,C,D=(l<v<=r for v in (a,b,c,d))
            z=(A!=B)+(C!=D)-(A!=D)-(B!=C)
            if z>0: plus|=1<<i
            if z<0: minus|=1<<i
        for i in range(len(arcs)):
            if (plus>>i)&1:
                assert not (minus & ~X[i])

    maxima=[]; pairs=0
    for b in range(2,N//2+1):  # all splits up to rotation
        s=(0,b); si=arcs.index(s)
        sep=[(0<a<=b)!=(0<c<=b) for a,c in arcs]
        crosses=[cross(s,l) for l in arcs]
        src=[i for i,t in enumerate(Ts) if t & bit[s]]
        dist=[-1]*len(Ts)
        for i in src: dist[i]=0
        Q=deque(src)
        while Q:
            i=Q.popleft()
            for h in range(n*i,n*(i+1)):
                j=nxt[h]
                if dist[j]!=-1 or not crosses[new[h]] or not sep[old[h]]:
                    continue
                # Both diagonals of this flip separate the split leaves:
                # exactly two vertices on each side, hence strict Ptolemy.
                assert sep[new[h]]
                dist[j]=dist[i]+1
                Q.append(j)
        assert min(dist)>=0, (N,s,dist.count(-1))
        maxima.append(max(dist))
        pairs+=len(Ts)*(N//2 if 2*b==N else N)
    assert pairs==len(Ts)*len(arcs)
    print("A"+str(n),"triangulations",len(Ts),"covered (T,split) pairs",pairs,
          "worst shortest strict-install lengths by chord length",maxima,flush=True)

tic=monotonic()
for N in range(7,14):
    test_routes(N)
print("seconds",round(monotonic()-tic,2))
```
