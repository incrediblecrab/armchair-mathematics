```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic

start = monotonic()
I = range(9)
F = 511
pc = int.bit_count
B = tuple(x | 1<<i for i,x in enumerate((164,305,168,338,329,196,148,38,11)))
Bt = tuple(sum(((v>>j)&1)<<i for i,v in enumerate(B)) for j in I)
triples = list(combinations(I,3))
ix = [tuple(i for i in I if m>>i&1) for m in range(512)]

def sig(v):
    return tuple(sorted((d for d in v if d),reverse=True))

@lru_cache(None)
def strip(ds,free):
    a = list(ds)
    for v in free:
        a.remove(v)
    return tuple(a)

@lru_cache(None)
def reduce_largest(ds,k,insert=0):
    return sig([v-(i<k) for i,v in enumerate(ds)] + [insert])

@lru_cache(maxsize=200000)
def fill(rl,rh,cl,ch,t):
    if not 0<=t<=min(sum(rl),sum(cl)) or sum(rl)+sum(rh)!=sum(cl)+sum(ch):
        return False
    if not rl:
        return all(sum(rh[:k])<=sum(min(k,v) for v in cl+ch)
                   for k in range(1,len(rh)+1))
    r = rl[0]
    return any(fill(rl[1:],rh,reduce_largest(cl,x),reduce_largest(ch,r-x),t-x)
               for x in range(max(0,r-len(ch)),min(r,len(cl),t)+1))

# Match the three free rows to the three free columns across C. A future
# partner column is distinguished until its required entry has been placed.
# Within each ordinary color class, using the largest capacities is exact
# by interchanging two columns on this row and one later row; neither
# ordinary column has any outstanding prescribed entry.
@lru_cache(maxsize=100000)
def prescribed(ob,rl,rh,cl,ch,t):
    if t<0:
        return False
    if not ob:
        return fill(rl,rh,cl,ch,t)
    low,r,c = ob[0]
    if c<=0 or r<=0:
        return False
    tail = ob[1:]
    for m in range(1<<len(tail)):
        left = r-1-pc(m)
        if left<0 or left>len(cl)+len(ch):
            continue
        st = tuple((b,v,w-((m>>h)&1)) for h,(b,v,w) in enumerate(tail))
        if any(w<=0 for b,v,w in st):
            continue
        pre = sum(not tail[h][0] for h in ix[m]) if low else 0
        for x in range(max(0,left-len(ch)),min(left,len(cl))+1):
            t2 = t-(x+pre if low else 0)
            a = reduce_largest(cl,x,0 if low else c-1)
            b = reduce_largest(ch,left-x,c-1 if low else 0)
            if prescribed(st,rl,rh,a,b,t2):
                return True
    return False

@lru_cache(maxsize=100000)
def common(rl,rh,cl,ch,t,frl,frh,fcl,fch):
    if len(frl)!=len(fch) or len(frh)!=len(fcl):
        return False
    args = (strip(rl,frl),strip(rh,frh),strip(cl,fcl),strip(ch,fch),t)
    for a in set(permutations(fch)):
        for b in set(permutations(fcl)):
            ob = tuple((True,r,c) for r,c in zip(frl,a))+tuple(
                       (False,r,c) for r,c in zip(frh,b))
            if prescribed(ob,*args):
                return True
    return False

def halves(seed,exc):
    out = []
    for T in triples:
        A = tuple(x for i,x in enumerate(seed) if i not in T)
        a = sum(pc(x)==4 for x in A)
        d = tuple(sum((x>>j)&1 for x in A) for j in I)
        by = {}
        for n in (range(2,6) if exc else range(1,5)):
            opts = {}
            for L in (m for m in range(512) if pc(m)==n):
                ll = sum(pc(x&L) for x in A if pc(x)==4)
                if ll>5:
                    continue
                used = {0}
                for x in A:
                    g = x & ((F^L) if pc(x)==4 else L)
                    used = {s | 1<<j for s in used for j in ix[g&~s]}
                free = [F^s for s in used]
                for e in (ix[F^L] if exc else (None,)):
                    c = tuple(5-((L>>j)&1)+(j==e)-d[j] for j in I)
                    if min(c)<0:
                        continue
                    key = (ll,sig(c[j] for j in ix[L]),sig(c[j] for j in ix[F^L]))
                    vals = opts.setdefault(key,set())
                    pos = sum(1<<j for j in I if c[j])
                    for p in free:
                        if not p&~pos:
                            vals.add((sig(c[j] for j in ix[p&L]),
                                      sig(c[j] for j in ix[p&~L])))
            by[n] = opts
        out.append((a,by))
    return out

U,V = halves(B,True),halves(Bt,False)
def levels(u,v):
    a,us = u
    b,vs = v
    best = 0
    for (f,cl,ch),cols in us[8-b].items():
        for (g,rl,rh),rows in vs[7-a].items():
            t = 5-f-g
            if t<0 or not fill(rl,rh,cl,ch,t):
                continue
            best = max(best,1)
            if not cols or not rows:
                continue
            best = 2
            for frl,frh in rows:
                for fcl,fch in cols:
                    if common(rl,rh,cl,ch,t,frl,frh,fcl,fch):
                        return 3
    return best

hist = Counter()
by = Counter()
example = {}
done = True
for i,u in enumerate(U):
    for j,v in enumerate(V):
        if monotonic()-start>265:
            done = False
            break
        k = levels(u,v)
        hist[k]+=1
        by[u[0],v[0],k]+=1
        example.setdefault(k,(triples[i],triples[j]))
    if not done:
        break
print("complete:",done,"tested",sum(hist.values()),"seconds",round(monotonic()-start,1))
print("cumulative degree-feasible / free triples have positive capacity in both halves / one common mixed matching before marking:",
      [sum(hist[k] for k in range(h,4)) for h in (1,2,3)])
print("common mixed matching by retained low counts:",
      [(a,b,by[a,b,3]) for a in range(3,7) for b in range(3,7)])
print("exclusive level counts and first triples:",[(k,hist[k],example[k]) for k in sorted(hist)])
```
