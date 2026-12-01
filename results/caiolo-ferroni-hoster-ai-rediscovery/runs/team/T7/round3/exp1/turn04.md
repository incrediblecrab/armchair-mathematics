```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, permutations
from math import comb

def disc(p):
    a,b,c = p
    return b*b-4*a*c

@cache
def incompatible(p,q):
    b = 2*p[1]*q[1]-4*(p[0]*q[2]+p[2]*q[0])
    a,c = disc(q),disc(p)
    return min(a,c)<0 or (b<0 and b*b>4*a*c)

def chow(r,g):
    return tuple(sum(g[i]*comb(r-1-2*i,j-i) for i in range(3)
                     if 0<=j-i<=r-1-2*i) for j in range(r))

def evaluate(r):
    core = {1<<i for i in range(r)} | {3,5,(1<<r)-2}
    unused = sorted(set(range(1,1<<r))-core)
    kernels = [sum(1<<v for v in range(1,1<<r) if not (v&w).bit_count()%2)
               for w in range(1,1<<r)]
    n,d = (1,2) if r==5 else (1,6)
    @cache
    def rk(s):
        basis = [0]*r
        k = 0
        while s:
            bit = s&-s
            s ^= bit
            v = bit.bit_length()-1
            while v:
                i = v.bit_length()-1
                if not basis[i]:
                    basis[i] = v
                    k += 1
                    break
                v ^= basis[i]
        return k

    @cache
    def pred(s):
        # Every hyperplane of a restriction is cut out by an ambient linear form.
        k = rk(s)
        return tuple((f,(s^f)&-(s^f)) for f in {s&z for z in kernels}
                     if f!=s and rk(f)==k-1)

    @cache
    def chains(f, after, prevup):
        if not f:
            return 1,0,0
        a=b=c=0
        for e,label in pred(f):
            up = label<after
            if prevup and up:
                continue
            u,v,w = chains(e,label,up)
            if up:
                assert w==0
                b+=u
                c+=v
            else:
                a+=u
                b+=v
                c+=w
        return a,b,c

    @cache
    def hyperplane(h,a):
        loc = {f:chains(f,b,False) for f,b in pred(h) if b>a}
        p = tuple(sum(w[j] for w in loc.values()) for j in range(3))
        shapes = sorted(set(loc.values())-{(0,0,0)})
        bad = any(disc(w)<0 for w in shapes) or any(
            incompatible(u,v) for u,v in combinations(shapes,2))
        return p,bad

    shapes, counts = set(), Counter()
    best = None
    for k in range(3):
        for ext in combinations(unused,k):
            cols = sorted(core | set(ext))
            top = sum(1<<i for i in cols)
            hdata = [(h,a,*hyperplane(h,a)) for h,a in pred(top)]
            g = tuple(sum(p[j] for _,_,p,_ in hdata) for j in range(3))
            bad = any(b for _,_,_,b in hdata)
            counts[k,"within-H local failure"] += bad
            counts[k,"matrices"] += 1
            for h,a,p,b in hdata:
                if any(p):
                    shapes.add(p)
                    value = d*d*p[0]-n*d*p[1]+n*n*p[2]
                    if best is None or value>best[0]:
                        best = (value,ext,p)
            if r==6 and ext in ((6,), (6,7), (14,30)):
                alltypes = Counter()
                for h,a,_,_ in hdata:
                    for f,b in pred(h):
                        if b>a:
                            alltypes[chains(f,b,False)] += 1
                print("case",ext,"G",g,"H*",chow(r,g),"D",disc(g),
                      "has incompatible terminals",any(incompatible(u,v) for u,v in combinations(sorted(alltypes),2)),
                      "in same H",bad)
                if ext==(14,30):
                    targets = [((3,4,8,16),(3,4,8,16,32)),
                               ((4,14,16,30,32,62),(2,4,8,14,16,30,32,62))]
                    polys = []
                    for F,H in targets:
                        f,h = (sum(1<<v for v in seq) for seq in (F,H))
                        h2,a,ph,_ = next(z for z in hdata if z[0]==h)
                        b = dict(pred(h))[f]
                        assert b>a
                        p = chains(f,b,False)
                        polys.append(p)
                        print(" terminal",F,H,"P",p,"multiplicity across matrix",alltypes[p],"H-group sum",ph)
                    mix = tuple(14*a+b for a,b in zip(*polys))
                    print(" 14P+Q",mix,"D",disc(mix))
    print("r",r,"all labeled: extensions,total,matrices with incompatible local profiles sharing H",
          [(k,counts[k,"matrices"],counts[k,"within-H local failure"]) for k in range(3)])
    print(" all nonzero H-group shapes",len(shapes),"t =",(-n,d),
          "max d^2 P_H(t), extension, attaining profile",best,flush=True)

for r in (5,6):
    evaluate(r)
```
