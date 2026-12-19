```python
from collections import Counter
from itertools import combinations

def rotations(F,n):
    nxt = [{} for _ in range(n)]
    for a,b,c in F:
        for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
            nxt[x][y] = z
    R = []
    for r in nxt:
        a = min(r)
        p = [a]
        while r[p[-1]] != a:
            p.append(r[p[-1]])
        assert len(p) == len(r)
        R.append(tuple(p))
    return R

def key(R):
    tag = min((len(p),len(R[b])) for p in R for b in p)
    best = None
    for a,p in enumerate(R):
        for b in p:
            if (len(p),len(R[b])) != tag:
                continue
            for sign in (-1,1):
                order, parent, labels, code = [a],[b],{a:0},[]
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

def grow(level,n):
    out = {}
    for F,R in level:
        for x,p in enumerate(R):
            keep = [f for f in F if x not in f]
            for i,j in combinations(range(len(p)),2):
                newF = tuple(keep + [(n if i<=t<j else x,a,p[(t+1)%len(p)])
                                     for t,a in enumerate(p)]
                             + [(x,p[i],n),(x,n,p[j])])
                newR = rotations(newF,n+1)
                out.setdefault(key(newR),(newF,newR))
    return list(out.values())

def trial(N,v,H,D,L,c,stats,examples,info):
    # The precolored graph on D is planar: delete low-low edges, then
    # replace each low vertex's remaining star by a clique on its high ends.
    # Require properness only on this auxiliary high graph, not on G.
    S = N[v]
    W = sorted(L,key=lambda x:(x not in S,-len(H[x])))
    high_seen = {c[x] for x in S if x in D}
    def extend(i,need_target):
        if i==len(W):
            return not need_target or len({c[x] for x in S}) >= 3
        x = W[i]
        banned = {c[y] for y in H[x] if y in c}
        for t in range(4):
            if t not in banned:
                c[x] = t
                ok = extend(i+1,need_target)
                del c[x]
                if ok:
                    return True
        return False

    label = (len(S),len(S&L))
    stats["high-precolorings",label] += 1
    if not extend(0,True):
        low_ok = extend(0,False)
        s = "target extension fails" if low_ok else "guard extension fails"
        stats[s,label] += 1
        examples.setdefault((s,label),(info,v,sorted(L),dict(c),sorted(high_seen)))
        return False
    return True

F = ((0,1,2),(0,3,1),(1,3,2),(2,3,0))
level = [(F,rotations(F,4))]
aggregate = Counter()
for n in range(4,11):
    assert len(level) == {4:1,5:1,6:2,7:5,8:14,9:50,10:233}[n]
    stats, examples = Counter(), {}
    for F,R in level:
        for apex in range(n):
            N = {x:set(R[x])-{apex} for x in range(n) if x!=apex}
            L = {x for x in N if len(N[x]) in (2,3)}
            D = set(N)-L
            targets = [x for x in D if len(N[x]) in (4,5) and N[x]&L]
            if not targets:
                continue
            H = {x:set() for x in N}
            for x in L:
                for a,b in combinations(N[x],2):
                    H[a].add(b)
                    H[b].add(a)
            for x in D:
                H[x].update(N[x]&D)
            order = sorted(D,key=lambda x:-len(H[x]&D))
            c = {}
            npre = [0]
            passed = Counter()
            def high(i,used):
                if i==len(order):
                    npre[0] += 1
                    for v in targets:
                        passed[v] += trial(N,v,H,D,L,c,stats,examples,(apex,F))
                    return
                x = order[i]
                banned = {c[y] for y in H[x] if y in c}
                for t in range(min(used+1,4)):
                    if t not in banned:
                        c[x] = t
                        high(i+1,max(used,t+1))
                        del c[x]
            high(0,0)
            assert npre[0]
            for v in targets:
                label = (len(N[v]),len(N[v]&L))
                if passed[v]==npre[0]:
                    stats["all extend",label] += 1
                elif passed[v]:
                    stats["some extend",label] += 1
                else:
                    stats["no high precoloring extends",label] += 1
                    examples.setdefault(("none",label),((apex,F),v,sorted(L)))
    aggregate.update(stats)
    print("disk order",n-1,"summary",dict(sorted(
        Counter({s:sum(k for (t,_),k in stats.items() if t==s)
                 for s,_ in stats}).items())),
          "first failure",next(iter(examples.items()),None),flush=True)
    if n<10:
        level = grow(level,n)
print("totals by (degree,#low neighbors)",dict(sorted(aggregate.items())))
```
