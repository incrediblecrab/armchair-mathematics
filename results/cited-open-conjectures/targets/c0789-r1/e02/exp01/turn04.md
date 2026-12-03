```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic

M = [[int(x) for x in r] for r in
     "1012343/2134013/1340132/2403131/1233410/2311304/5121221".split("/")]
Q = [[int(x)-3 for x in r] for r in
     "4345634/5443340/4433265/5330424/4504323/5024233/4454114".split("/")]
c = (1,2,3,4,5,6,-7)
D = [sum(a*b for a,b in zip(q,c))%15 for q in Q]

def dist(x,y):
    return min((x-y)%15,(y-x)%15)

# A pair of arcs, modulo translation and simultaneous reversal.
# Both directions of a finite edge use the same canonical edge start.
def pairkey(a,x,b,y):
    def direct(a,b,h):
        if a>b:
            a,b,h=b,a,-h
        h%=15
        if a==b:
            h=min(h,15-h)
        return (a*16+b)*15+h
    return min(direct(a,b,y-x),direct(a^1,b^1,y-x))

def seeds(m,q,d):
    cells=[]
    for j,(k,w,step) in enumerate(zip(m,q,c)):
        if not k:
            continue
        options=[]
        for pos in combinations(range(15),(k+w)//2):
            other=sorted(set(range(15))-set(pos))
            for neg in combinations(other,(k-w)//2):
                tails=pos+tuple((x+step)%15 for x in neg)
                heads=neg+tuple((x+step)%15 for x in pos)
                if d in tails or 0 in heads or len(set(tails))<k or len(set(heads))<k:
                    continue
                same=[dist(x,y) for part in (pos,neg) for x,y in combinations(part,2)]
                opp=[dist(x,y) for x in pos for y in neg]
                if len(set(same))<len(same) or len(set(opp))<len(opp) or dist(0,d) in opp:
                    continue
                # Resources: column choice, tails, heads, same-sign and
                # opposite-sign autocorrelation distances.
                used=(j,)+tuple(7+x for x in tails)+tuple(22+x for x in heads)
                used+=tuple(36+x for x in same)+tuple(43+x for x in opp)
                arcs=tuple((2*j,x) for x in pos)+tuple((2*j+1,x) for x in neg)
                options.append((used,arcs))
        cells.extend(options)
    n=len(cells)
    needed=set(j for j,k in enumerate(m) if k)
    needed.update(7+x for x in range(15) if x!=d)
    needed.update(22+x for x in range(1,15))
    needed.update(36+x for x in range(1,8))
    needed.update(43+x for x in range(1,8) if x!=dist(0,d))
    cover={col:0 for col in needed}
    for i,(used,_) in enumerate(cells):
        for col in used:
            cover[col]|=1<<i
    conflict=[]
    for used,_ in cells:
        mask=0
        for col in used:
            mask |= cover[col]
        conflict.append(mask)
    out=[]
    nodes=0
    def dfs(avail,remaining,arcs):
        nonlocal nodes
        nodes+=1
        if not remaining:
            arcs=arcs+((14,0),(15,d))
            f=frozenset(pairkey(a,x,b,y) for (a,x),(b,y) in combinations(arcs,2))
            assert len(arcs)==16 and len(f)==120
            out.append((f,arcs))
            return
        best=None
        count=n+1
        for col in remaining:
            hits=avail&cover[col]
            z=hits.bit_count()
            if z<count:
                if not z:
                    return
                count,best=z,hits
        while best:
            low=best&-best
            best^=low
            i=low.bit_length()-1
            used,extra=cells[i]
            dfs(avail & ~conflict[i],remaining.difference(used),arcs+extra)
    dfs((1<<n)-1,needed,())
    return out,n,nodes

pools=[]
print("oriented steps",c,"infinity neighbors (0,d)",D,flush=True)
for i,(m,q,d) in enumerate(zip(M,Q,D)):
    start=monotonic()
    pool,n,nodes=seeds(m,q,d)
    print("row",i,"cell options",n,"exact-cover nodes",nodes,
          "self-compatible factors",len(pool),"seconds",round(monotonic()-start,2),flush=True)
    pools.append(pool)

def compat(pool,other):
    blocked={}
    for i,(f,_) in enumerate(other):
        for k in f:
            blocked[k]=blocked.get(k,0) | (1<<i)
    full=(1<<len(other))-1
    result=[]
    for f,_ in pool:
        bad=0
        for k in f:
            bad |= blocked.get(k,0)
            if bad==full:
                break
        result.append(full^bad)
    return result

C={}
for i in range(7):
    for j in range(i+1,7):
        C[i,j]=compat(pools[i],pools[j])
print("compatible factor pairs, upper triangle:",
      [[sum(a.bit_count() for a in C[i,j]) for j in range(i+1,7)] for i in range(6)],flush=True)

def extend(t,allowed):
    i=len(t)
    if i==7:
        return t
    bits=allowed[i]
    while bits:
        lo=bits&-bits
        bits^=lo
        k=lo.bit_length()-1
        new=allowed[:]
        for j in range(i+1,7):
            new[j]&=C[i,j][k]
            if not new[j]:
                break
        else:
            ans=extend(t+(k,),new)
            if ans is not None:
                return ans
    return None

ans=extend((),[(1<<len(p))-1 for p in pools])
print("complete compatible transversal:",ans)
if ans is not None:
    print("seed arc lists:",[pools[i][k][1] for i,k in enumerate(ans)])
```
