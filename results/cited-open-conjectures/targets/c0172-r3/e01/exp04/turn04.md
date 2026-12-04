```python
from itertools import product
from functools import lru_cache
from time import monotonic
from random import Random

# A frontier records its line colors and, at each vertex, the palette
# already supplied by radial edges, the hub (if adjacent), and the last
# sector. 15 means "already satisfied", including by an incident lock.
# No internal ordinary vertex is forgotten before the two sides are united.
def run(d, cap, seconds):
    tic = monotonic()
    rng = Random(134+d)
    lines = [x for x in product(range(4), repeat=d+1)
             if x[0]<3 and all(a!=b for a,b in zip(x,x[1:]))]
    alphabet = list(product(range(6), repeat=d))
    def norm(m): return 15 if m.bit_count()>=3 else m
    def base(x):
        return tuple((1<<(3 if j==0 else x[j-1])) |
                     ((1<<x[j+1]) if j<d else 0) for j in range(d+1))
    def half(x,y,w):
        if x[0]==y[0]: return
        L=[b | (1<<v) for b,v in zip(base(x),y)]
        R=[b | (1<<v) for b,v in zip(base(y),x)]
        for j,k in enumerate(w):
            a,b,c,e=x[j],y[j],y[j+1],x[j+1]
            if k<4:
                p,q,s,t=(a,c,b,e) if k<2 else (b,e,a,c)
                if s in (p,q) or t in (p,q) or (p!=q and (s!=t)!=bool(k%2)):
                    return
                L[j]=L[j+1]=R[j]=R[j+1]=15
            elif k==4:
                L[j] |= 1<<c
                R[j+1] |= 1<<a
            else:
                L[j+1] |= 1<<b
                R[j] |= 1<<e
        return tuple(map(norm,L)),tuple(map(norm,R))
    rec=[]
    S={x:{base(x)} for x in lines}
    for t,w in enumerate(alphabet):
        for x,y in product(lines,repeat=2):
            h=half(x,y,w)
            if h is not None:
                l,r=h
                rec.append((t,x,l,y,r))
                S[y].add(r)
    seam=tuple(range(d+1))
    initial=base(seam)
    endcolor=2 if d==1 else 0
    initial=initial[:-1]+(initial[-1] | (1<<endcolor),)
    S[seam].add(initial)
    states=[(x,p) for x in lines for p in sorted(S[x])]
    ids={s:i for i,s in enumerate(states)}
    rows=[[0]*len(states) for _ in alphabet]
    def dominates(p,q): return all(a&b==b for a,b in zip(p,q))
    down={(x,p):sum(1<<ids[x,q] for q in S[x] if dominates(p,q))
          for x,p in states}
    @lru_cache(None)
    def compatible(x,l):
        return [ids[x,p] for p in S[x]
                if all((a|b).bit_count()>=3 for a,b in zip(p,l))]
    for t,x,l,y,r in rec:
        mask=down[y,r]
        for i in compatible(x,l): rows[t][i] |= mask
    start=1<<ids[seam,initial]
    # Returning to at least the initial supply makes strips concatenable.
    finish=sum(1<<ids[seam,p] for p in S[seam] if dominates(p,initial))
    print("frontier",d,len(lines),"lines",len(states),"states",flush=True)

    def engine(M):
        N=len(states)
        @lru_cache(maxsize=24000)
        def byte(pos,b):
            out=[0]*len(M)
            while b:
                v=b&-b; b-=v
                j=8*pos+v.bit_length()-1
                for t,row in enumerate(M): out[t] |= row[j]
            return tuple(out)
        def children(s):
            acc=[0]*len(M)
            for i,b in enumerate(s.to_bytes((s.bit_length()+7)//8,'little')):
                if b:
                    acc=[a|v for a,v in zip(acc,byte(i,b))]
            return acc
        return children
    trans=[[0]*len(states) for _ in alphabet]
    for t,row in enumerate(rows):
        for i,v in enumerate(row):
            while v:
                b=v&-v; v-=b
                trans[t][b.bit_length()-1] |= 1<<i
    F,B=engine(rows),engine(trans)

    def advance(sets,f):
        raw={v for s in sets for v in f(s)}
        # Keep lower bounds. Inclusion pruning is exact; replacing a group
        # by its intersection is conservative, so can never certify a false
        # positive. A failed intersection test is not a rejecting word.
        keep=[]
        for s in sorted(raw,key=int.bit_count):
            if not any((p&s)==p for p in keep):
                keep.append(s)
                if len(keep)>4*cap: break
        if len(keep)<=cap: return keep
        # Each raw set must dominate at least one returned representative.
        keep=keep[:cap]
        for s in sorted(raw,key=int.bit_count):
            if any((p&s)==p for p in keep): continue
            candidates=rng.sample(range(len(keep)),min(24,len(keep)))
            j=min(candidates,key=lambda k: (keep[k]&~s).bit_count())
            keep[j] &= s
        return list(set(keep))
    def universal(left,right):
        return all(all(a&b for b in right) for a in left)

    fl,bl=[[start]],[[finish]]
    certified=set()
    for k in range(1,11):
        fl.append(advance(fl[-1],F))
        bl.append(advance(bl[-1],B))
        for n in (2*k-1,2*k):
            if universal(fl[n//2],bl[(n+1)//2]): certified.add(n)
        print("layers",d,"half-length",k,"families",len(fl[-1]),len(bl[-1]),
              "min sizes",min(map(int.bit_count,fl[-1])),min(map(int.bit_count,bl[-1])),
              "certified seam-return lengths",sorted(certified),
              "sec",round(monotonic()-tic,2),flush=True)
        if all(n in certified for n in range(8,14)) or monotonic()-tic>seconds:
            break
        if 0 in fl[-1] or 0 in bl[-1]: break
    # Odd seam returns necessarily see all 3 inner colors. For even
    # lengths a concatenation containing an odd return or the previously
    # verified full-palette six-sector strip suffices for the bare hub.
    return certified

run(1,160,20)
run(2,450,180)
```
