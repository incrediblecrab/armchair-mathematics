```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import gcd

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def D(p):
    a,b,c = p
    return b*b-4*a*c

@cache
def incompatible(p,q):
    A,C = D(q),D(p)
    B = 2*p[1]*q[1]-4*(p[0]*q[2]+p[2]*q[0])
    return min(A,C)<0 or (B<0 and B*B>4*A*C)

def failing(shapes):
    return any(D(p)<0 for p in shapes) or any(incompatible(p,q) for p,q in combinations(shapes,2))

def sums(table):
    return {tuple(p) for p in table.values() if any(p)}

def terminal_data(r, cols, ann):
    top = (1<<len(cols))-1
    perp = [ann[0]]*(top+1)
    cl = {ann[0]:0}
    for s in range(1,top+1):
        bit = s & -s
        u = perp[s^bit] & ann[cols[bit.bit_length()-1]]
        perp[s] = u
        cl[u] = s
    lower = defaultdict(list)
    for f in cl.values():
        left = top^f
        while left:
            bit = left & -left
            h = cl[perp[f|bit]]
            lower[h].append((f,bit))
            left &= ~h

    @cache
    def down(f, label, ascent):
        if not f:
            return 1,0,0
        a=b=c=0
        for e,l in lower[f]:
            inc = l<label
            if inc and ascent:
                continue
            u,v,w = down(e,l,inc)
            if inc:
                assert w==0
                b+=u
                c+=v
            else:
                a+=u
                b+=v
                c+=w
        return a,b,c

    ix = {v:1<<i for i,v in enumerate(cols)}
    triangles = [ix[x]|ix[y]|ix[x^y] for x,y in combinations(cols,2) if x^y>y and x^y in ix]
    seed_union = sum(ix[x] for x in (1,2,3,4,5))
    @cache
    def tags(f):
        tr = [t for t in triangles if t&f==t]
        return (int(bool(tr)), int(any(t&u for t,u in combinations(tr,2))), int(f&seed_union==seed_union))

    by_f,by_h = defaultdict(lambda:[0,0,0]),defaultdict(lambda:[0,0,0])
    shapes = defaultdict(dict)
    for h,last in lower[top]:
        for f,b in lower[h]:
            if b<last:
                continue
            p = down(f,b,False)
            if not any(p):
                continue
            shapes[p].setdefault(tags(f),(f,h))
            for i,n in enumerate(p):
                by_f[f][i]+=n
                by_h[h][i]+=n
    down.cache_clear()
    tags.cache_clear()
    return shapes,sums(by_f),sums(by_h)

for r in (5,6):
    core = {1<<i for i in range(r)} | {3,5,(1<<r)-2}
    unused = sorted(set(range(1,1<<r))-core)
    group = []
    for ab in permutations((1,2)):
        for end in permutations(range(3,r)):
            p = (0,)+ab+end
            group.append([sum(1<<p[i] for i in bits(v)) for v in range(1<<r)])
    ann = [sum(1<<w for w in range(1<<r) if not (v&w).bit_count()%2) for v in range(1<<r)]
    stats, first = Counter(), {}
    union = [set(),set()]
    for k in range(3):
        for ext in combinations(unused,k):
            if any(tuple(sorted(g[v] for v in ext)) < ext for g in group):
                continue
            cols = sorted(core | set(ext))
            shapes,sf,sh = terminal_data(r,cols,ann)
            stats[k,"tested"] += 1
            for i,(name,S) in enumerate((("F",sf),("H",sh))):
                union[i].update(S)
                stats[k,name] += failing(sorted(S))
            found = set()
            for p,q in combinations(sorted(shapes),2):
                if not incompatible(p,q):
                    continue
                found.add("any")
                for tag,fp in shapes[p].items():
                    for tag2,fq in shapes[q].items():
                        for j,name in enumerate(("triangle","overlap","seed")):
                            if tag[j] or tag2[j]:
                                found.add(name)
                                if name not in first:
                                    def decode(pair):
                                        return tuple(tuple(cols[i] for i in bits(s)) for s in pair)
                                    first[name] = (ext,p,decode(fp),q,decode(fq))
            for name in found:
                stats[k,name]+=1
    print("r",r,"rows k,tested,unmerged incompatible,involving triangle,overlap,seed overlap,grouped F incompatible,grouped H incompatible")
    for k in range(3):
        print(k, *(stats[k,name] for name in ("tested","any","triangle","overlap","seed","F","H")))
    for name in first:
        print(name, "first", first[name])
    for name,S in zip(("F","H"),union):
        for l in range(2,201):
            sep = None
            for n in range(1,l):
                d = l-n
                if gcd(n,d)!=1:
                    continue
                if all(d*d*a-n*d*b+n*n*c < 0 for a,b,c in S):
                    sep = (n,d,max(d*d*a-n*d*b+n*n*c for a,b,c in S))
                    break
            if sep:
                break
        print("grouped by",name,"distinct nonzero",len(S),"strict separator (n,d,max d^2 P(-n/d))",sep)
```
