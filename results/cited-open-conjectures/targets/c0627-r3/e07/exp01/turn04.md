```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic

# Keep the original m equal-parity pairs AND h pairs in one nonzero
# parity direction. Group the smaller kind temporarily into quartets,
# then reopen them in every way. If the larger kind was the offset
# kind, subtract its common parity representative from every pair sum,
# and twice that representative from each quartet sum. The change on
# a selection of weighted size 4,12,20 is zero in C_4^6.
start = monotonic()
ALL = (1 << 64) - 1
LOW = [sum(1 << x for x in range(64) if not (x & (1 << j))) for j in range(6)]
def shift(s, v):
    while v:
        z = v & -v
        l = LOW[z.bit_length()-1]
        s = ((s & l) << z) | ((s & (ALL ^ l)) >> z)
        v ^= z
    return s
def bits(s):
    while s:
        z = s & -s
        yield z.bit_length()-1
        s ^= z

# Unlabelled binary-kernel census, with the column labels carried along.
root = ((0,), (), (), (), (), ())
def equiv(A,B):
    ca,ga,ha = A[2:5]
    cb,gb,hb = B[2:5]
    opt = [[j for j,h in enumerate(hb) if h==v] for v in ha]
    order = sorted(range(len(ca)), key=lambda i:len(opt[i]))
    def rec(k, used, cells):
        if k==len(order):
            return True
        i = order[k]
        seen = set()
        for j in opt[i]:
            if (used>>j)&1 or cb[j] in seen:
                continue
            seen.add(cb[j])
            nxt=[]
            for x,y in cells:
                p,q=x&ca[i],y&cb[j]
                if p.bit_count()!=q.bit_count():
                    break
                if p: nxt.append((p,q))
                if p!=x: nxt.append((p^x,q^y))
            else:
                if rec(k+1,used|(1<<j),nxt):
                    return True
        return False
    return rec(0,0,list(zip(ga,gb)))

def extend(old,a,b):
    n=a+b
    top=1<<(n-1)
    pm=(1<<a)-1
    bw=[16*(x&pm).bit_count()+(x>>a).bit_count() for x in range(top*2)]
    bad=[k//16+2*(k%16) in (4,12,20) for k in bw]
    buckets=defaultdict(list)
    def insert(W,F,C,L):
        groups={}
        for i,x in enumerate(W):
            k=bw[x]
            groups[k]=groups.get(k,0)|(1<<i)
        keys=sorted(groups)
        G=tuple(groups[k] for k in keys)
        H=tuple((int(i>=a),tuple((v&g).bit_count() for g in G)) for i,v in enumerate(C))
        key=(tuple((k,g.bit_count()) for k,g in zip(keys,G)),tuple(sorted(H)))
        o=(W,F,C,G,H,L)
        if not any(equiv(o,p) for p in buckets[key]):
            buckets[key].append(o)
    for W,F,C,_,__,L in old:
        if len(F)<6:
            insert(W,F+(n-1,),C+(0,),L+(1<<len(F),))
        reps=[0]
        for j in F:
            reps += [x|(1<<j) for x in reps]
        h=len(W)
        full=(1<<h)-1
        for label,v in enumerate(reps):
            p=v|top
            if any(bad[x^p] for x in W):
                continue
            nc=tuple(c|((c^(full if v&(1<<i) else 0))<<h) for i,c in enumerate(C))+(full<<h,)
            insert(W+tuple(x^p for x in W),F,nc,L+(label,))
    return [p for bucket in buckets.values() for p in bucket]

def outside_ok(A,C,omit):
    # Two partial odd blocks use two weight units; all other
    # completely selected blocks must contribute 2, 10, or 18.
    dp=[1]+[0]*18
    for v,w in [(v,1) for v in A]+[(v,2) for i,v in enumerate(C) if i not in omit]:
        for k in range(18,w-1,-1):
            dp[k] |= shift(dp[k-w],v)
    return ALL ^ (dp[2]|dp[10]|dp[18])

def can_split(A,C,b):
    # The odd pair sums have the form u+2x with 2u=2d and d!=0.
    # A packed quartet labelled c gives two choices x,x^c^d of
    # singleton high labels. For these b<=6 cases, at most three
    # packed blocks (including a possible lone pair) can be partial.
    # Thus every new kernel test uses precisely two partial blocks.
    s=b//2
    dummy=len(C)
    assert s+(b%2)<=3
    cache={}
    def domain(i,j,d):
        k=(i,j)
        if k not in cache:
            cache[k]=[outside_ok(A,C,k),{}]
        ok,tab=cache[k]
        if d not in tab:
            allowed=shift(ok,d)
            if i!=dummy:
                allowed &= shift(allowed,C[i]^d)
            if j!=dummy:
                allowed &= shift(allowed,C[j]^d)
            tab[d]=allowed
        return tab[d]
    for split in combinations(range(len(C)),s):
        inds=split+((dummy,) if b&1 else ())
        for d in range(1,64):
            i,j=inds[:2]
            e=domain(i,j,d)
            if not e:
                continue
            if len(inds)==2:
                return split,d,(0,next(bits(e)))
            k=inds[2]
            f,g=domain(i,k,d),domain(j,k,d)
            if f and g:
                for x in bits(e):
                    inter=f&shift(g,x)
                    if inter:
                        return split,d,(0,x,next(bits(inter)))
    return None

def verify(A,C,b,result):
    split,d,X=result
    odds=[]
    for j,x in zip(split,X):
        odds.extend((x,x^C[j]^d))
    if b&1:
        odds.append(X[-1])
    U=[c for j,c in enumerate(C) if j not in split]
    D={(0,0,0):1}
    for v,w,odd in [(v,1,0) for v in A]+[(v,1,1) for v in odds]+[(v,2,0) for v in U]:
        E=D.copy()
        for (h,o,x),cnt in D.items():
            dest=h+w,o+odd,x^v
            E[dest]=E.get(dest,0)+cnt
        D=E
    counts=[sum(cnt for (h,o,x),cnt in D.items() if h==w and o%2==0 and
                x==(d if o%4==2 else 0)) for w in (4,12,20)]
    assert counts==[0,0,0]
    return (A,odds,U,d,counts)

cases=[(10,3,2),(9,5,2),(8,6,2),(7,6,2)]
P=[[root]]
for a in range(1,11):
    P.append(extend(P[-1],a,0))
for a,b,u in cases:
    t=b//2+u
    O=P[a]
    for j in range(1,t+1):
        O=extend(O,a,j)
    surv=Counter()
    first=None
    for o in O:
        L=o[-1]
        result=can_split(L[:a],L[a:],b)
        if result is not None:
            surv[len(o[1])]+=1
            if first is None:
                first=verify(L[:a],L[a:],b,result)
    print("even pairs,odd pairs,independent quartets",a,b,u,
          "base classes",len(O),"splittable base classes by base rank",dict(sorted(surv.items())),
          "first (even labels,odd high labels,quartets,d,forbidden counts)",first,
          "elapsed",round(monotonic()-start,1),flush=True)
```
