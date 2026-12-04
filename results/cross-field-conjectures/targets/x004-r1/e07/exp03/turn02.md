```python
from itertools import product
from functools import lru_cache
from collections import Counter

orders = {
    5: [(3,1,2,4,0), (3,2,0,4,1), (1,3,2,4,0), (3,1,0,4,2)],
    6: [(3,5,2,1,0,4), (5,1,3,2,0,4), (5,2,3,1,0,4), (1,5,3,2,0,4)],
}

def insert(r,g,j):
    return r[:j]+(g,)+r[j:]

def swap(p,i,j):
    r = p[i]
    s = r[:j]+(r[j+1],r[j])+r[j+2:]
    return (p[0],s) if i else (s,p[1])

def diagnose(k, truth):
    m = 2*k+2
    B = set(range(k,2*k))
    A = set(range(k))
    x,y = 2*k,2*k+1
    early = [A|{x}, A|{y}]
    late = [B|{y}, B|{x}]
    vals = [[m-1-r.index(g) for g in range(m)] for r in truth]
    bits = tuple(1<<g for g in range(m))

    @lru_cache(None)
    def rr(p):
        seen = own = end = 0
        h = [0,0]
        for t in range(m):
            i = t&1
            r = p[i]
            j = h[i]
            while seen & bits[r[j]]:
                j += 1
            g = r[j]
            h[i] = j+1
            seen |= bits[g]
            if not i:
                own |= bits[g]
            if g not in B:
                end = t+1
        # end is the zero-based start turn of the maximal pure-B suffix.
        return own,end

    full = (1<<m)-1

    @lru_cache(None)
    def value(i, own):
        s = own if not i else full^own
        return sum(vals[i][g] for g in range(m) if s&bits[g])

    @lru_cache(None)
    def options(p,i):
        base = value(i,rr(p)[0])
        gains = tuple(value(i,rr(swap(p,i,j))[0])-base for j in range(m-1))
        return gains,max(0,max(gains))

    parent = {truth:None}
    queue = [truth]
    examples = [{},{}]  # 0: both items in core; 1: agent's augmented block
    def path(p):
        result = []
        while parent[p] is not None:
            p,move = parent[p]
            result.append(move)
        return tuple(result[::-1])

    edges = 0
    for p in queue:
        for i in (0,1):
            gains,best = options(p,i)
            if not best:
                continue
            for j,gain in enumerate(gains):
                if gain != best:
                    continue
                q = swap(p,i,j)
                move = (i+1,j+1)
                edges += 1
                if q not in parent:
                    parent[q] = p,move
                    queue.append(q)
                pair = set(p[i][j:j+2])
                for mode in (0,1):
                    D = examples[mode]
                    E = early[i] if mode else A
                    L = late[i] if mode else B
                    if pair <= E and "switch" not in D:
                        a,b = rr(p)[1],rr(q)[1]
                        if max(a,b)<m and (a-b)%2:
                            D["switch"] = (path(p),move,"gain",gain,
                                           "one-based suffix start turns",(a+1,b+1))
                    if not pair <= L or "flip" in D:
                        continue
                    u = 1-i
                    E2 = early[u] if mode else A
                    old,oldbest = options(p,u)
                    new,newbest = options(q,u)
                    for h in range(m-1):
                        if not set(p[u][h:h+2]) <= E2 or old[h]==new[h]:
                            continue
                        entry = (path(p),move,"late gain",gain,
                                 "fixed early cut",(u+1,h+1),
                                 "gains",(old[h],new[h]),
                                 "max gains incl. stay",(oldbest,newbest))
                        D.setdefault("interaction",entry)
                        if (old[h]==oldbest and oldbest>0) != (new[h]==newbest and newbest>0):
                            D["flip"] = entry
                            break
    out = len(queue),edges,examples
    rr.cache_clear()
    value.cache_clear()
    options.cache_clear()
    return out

for k,chosen in orders.items():
    A = tuple(range(k))
    B = tuple(range(k,2*k))
    x,y = 2*k,2*k+1
    counts = [Counter(),Counter()]
    witnesses = [{},{}]
    V = E = maxv = 0
    for a,b in product(chosen,repeat=2):
        for i,j,h,l in product((1,k-1),repeat=4):
            truth = (insert(A,x,i)+insert(B,y,j),
                     insert(a,y,h)+insert(tuple(k+g for g in b),x,l))
            v,e,examples = diagnose(k,truth)
            V += v
            E += e
            maxv = max(maxv,v)
            for mode,D in enumerate(examples):
                for tag in D:
                    counts[mode][tag] += 1
                    witnesses[mode].setdefault(tag,(truth,D[tag]))
                for tag in ("interaction","flip"):
                    if "switch" in D and tag in D:
                        key = "switch+"+tag
                        counts[mode][key] += 1
                        witnesses[mode].setdefault(key,(truth,D["switch"],D[tag]))
    print("m",2*k+2,"Borda BR graphs V/E/maxV",V,E,maxv)
    for mode in (0,1):
        print(("core only","augmented blocks")[mode],"truth counts",dict(counts[mode]))
        for tag in ("switch+flip","switch+interaction","switch","flip","interaction"):
            if tag in witnesses[mode]:
                print("first",tag,witnesses[mode][tag])
                if tag.startswith("switch+"):
                    break
```
