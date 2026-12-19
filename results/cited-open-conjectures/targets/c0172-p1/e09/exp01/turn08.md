```python
from collections import Counter
from itertools import combinations, product

def rotations(F, n):
    nxt = [{} for _ in range(n)]
    for a,b,c in F:
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            nxt[i][j] = k
    R = []
    for r in nxt:
        p = [min(r)]
        while r[p[-1]] != p[0]:
            p.append(r[p[-1]])
        assert len(p) == len(r)
        R.append(tuple(p))
    return R

def key(R):
    tag = min((len(p),len(R[y])) for p in R for y in p)
    best = None
    for a,p in enumerate(R):
        for b in p:
            if (len(p),len(R[b])) != tag:
                continue
            for sign in (-1,1):
                order, parent, labels, code = [a], [b], {a:0}, []
                for i,x in enumerate(order):
                    r = R[x]
                    j = r.index(parent[i])
                    code.append(len(r))
                    for t in range(len(r)):
                        y = r[(j+sign*t)%len(r)]
                        if y not in labels:
                            labels[y] = len(order)
                            order.append(y)
                            parent.append(x)
                        code.append(labels[y])
                z = bytes(code)
                if best is None or z < best:
                    best = z
    return best

def sphere_level(F,n):
    R = rotations(F,n)
    stack, seen = [(F,R)], {key(R)}
    while stack:
        F,R = stack.pop()
        yield F,R
        side = {(a,b):(c,i) for i,(u,v,w) in enumerate(F)
                for a,b,c in ((u,v,w),(v,w,u),(w,u,v))}
        for (x,y),(a,i) in side.items():
            b,j = side[y,x]
            if x>y or b in R[a]:
                continue
            ff = list(F)
            ff[i],ff[j] = (a,x,b),(b,y,a)
            rr = rotations(ff,n)
            k = key(rr)
            if k not in seen:
                seen.add(k)
                stack.append((ff,rr))

def audit(R,apex,stats):
    rim = R[apex]
    B = set(rim)
    N = {x:set(p)-{apex} for x,p in enumerate(R) if x!=apex}
    L = {x for x in N if len(N[x])<=3}
    D = N.keys()-L
    if not D:
        stats["subcubic",len(N),len(B)] += 1
        return
    rem = set(L)
    pieces = []
    while rem:
        stack = [rem.pop()]
        C = set(stack)
        while stack:
            new = N[stack.pop()] & rem
            stack.extend(new)
            rem -= new
            C |= new
        if len(C)==1:
            pieces.append(("single",C,None,()))
        elif C-B:
            assert len(C)==2 and len(C-B)==1
            a,b = C
            pq = N[a]-{b}
            assert pq == N[b]-{a} and len(pq)==2 and pq<=D
            p,q = pq
            assert p in N[q]
            pieces.append(("paired",C,None,tuple(pq)))
        elif C==B:
            h, = D
            assert N[h]==B
            for i,x in enumerate(rim):
                assert N[x]=={h,rim[i-1],rim[(i+1)%len(rim)]}
            pieces.append(("wheel",C,h,()))
        else:
            starts = [i for i,x in enumerate(rim) if x in C and rim[i-1] not in C]
            i, = starts
            r = len(C)
            xs = [rim[(i+t)%len(rim)] for t in range(r)]
            assert set(xs)==C
            p = R[xs[0]]
            j = p.index(xs[1])
            h, = {p[j-1],p[(j+1)%len(p)]}-{apex}
            assert h in D
            a,b = rim[i-1],rim[(i+r)%len(rim)]
            for left,x,right in zip([a]+xs,xs,xs[1:]+[b]):
                assert N[x]=={h,left,right}
            ends = tuple(x for x in (a,b) if x!=h)
            assert set(ends)<=D and len(set(ends))==len(ends)
            assert all(x in N[h] for x in ends)
            assert r+len(ends)>=3
            if not ends:
                assert N[h]==C
            pieces.append(("run",C,h,ends))
    for typ,C,h,ends in pieces:
        stats["piece",typ] += 1
    for v in D:
        d = len(N[v])
        if d not in (4,5):
            continue
        if not (N[v]&L):
            typ = "delete high target, insert triangle"
        elif any(t=="paired" and v in ends for t,C,h,ends in pieces):
            typ = "paired lows"
        elif any(t=="wheel" and v==h for t,C,h,ends in pieces):
            typ = "wheel hub"
        elif any(t=="run" and v==h for t,C,h,ends in pieces):
            typ = "run hub"
        else:
            typ = "independent endpoint lists"
            for t,C,h,ends in pieces:
                Z = N[v]&C
                if not Z or t=="single":
                    continue
                assert t=="run" and v in ends and len(Z)==1 and v in B
                x, = Z
                j = R[v].index(x)
                assert {R[v][j-1],R[v][(j+1)%len(R[v])]}=={apex,h}
        stats["target",d,typ] += 1

F = [(0,1,2),(0,3,1),(1,3,2),(2,3,0)]
known = [1,1,2,5,14,50,233,1249]
total = Counter()
for n,k in enumerate(known,4):
    st = Counter()
    rep = 0
    for faces,R in sphere_level(F,n):
        rep += 1
        for apex in range(n):
            audit(R,apex,st)
    assert rep==k
    total.update(st)
    print("disk order",n-1,"apex deletions",n*rep,
          "target classifications",sum(m for t,m in st.items() if t[0]=="target"),
          flush=True)
    a,b,c = F.pop()
    F.extend([(a,b,n),(b,c,n),(c,a,n)])
print("structural audit",dict(sorted(total.items())))

# Two pairs with common high ends 0,1: adding edge 01 to the
# two-quadrilateral control produces an actual quadrilateral disk.
outer = (0,2,1,4)
bounded = [(0,2,3),(2,1,3),(1,0,3),(0,1,5),(1,4,5),(4,0,5)]
N = [set() for _ in range(6)]
inc = Counter()
for f in [outer]+bounded:
    for a,b in zip(f,f[1:]+f[:1]):
        N[a].add(b)
        N[b].add(a)
        inc[tuple(sorted((a,b)))] += 1
assert set(inc.values())=={2} and 6-len(inc)+7==2
T = list(combinations(sorted(N[0]),3))
counts = Counter()
for w in product(range(4),repeat=6):
    seen = [len({w[y] for y in p}) for p in N]
    if min(seen[2:])<3:
        continue
    counts["low"] += 1
    counts["full"] += min(seen)>=3
    for t in T:
        counts[t] += len({w[i] for i in t})==3
print("actual disk: outer",outer,"bounded",bounded,"protected maps",counts["low"],
      "valid maps",counts["full"],"triple counts",[(t,counts[t]) for t in T])
```
