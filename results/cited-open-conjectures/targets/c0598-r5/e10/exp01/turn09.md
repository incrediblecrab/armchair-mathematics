```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import defaultdict, Counter

# Extract small, individually replayable certificates for the last four
# profiles. Naming a reply with a specified vacancy pair fixes its entire
# mask on the ten-vertex seed, and its edge to the opening robber is forced.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def add(h,m):
    return tuple(x|(((m>>i)&1)<<len(h)) for i,x in enumerate(h))+(m,)
def no6(h):
    def dfs(i,f,d):
        return d==6 or any(dfs(j,f&~h[i]&~(1<<i),d+1) for j in bits(f&h[i]))
    return not any(dfs(i,((1<<len(h))-1)^(1<<i),1) for i in range(len(h)))
def mask(profile,pair):
    return pair|(((pair if profile&1 else 0)|((31^pair) if profile&2 else 0))<<5)
seed=tuple((31^(1<<i))|(1<<(i+5)) for i in range(5))+tuple(1<<i for i in range(5))
def singleok(h,m,prof,req):
    q=m&31
    if not q:return False
    if q.bit_count()==1:
        if any((m>>i)&1 and (h[i]&31).bit_count()==1 and (h[i]&31)!=q for i in range(5,len(h))):return False
        for pair,r in req:
            if bool(m&(1<<r))!=bool(prof&(1 if pair&q else 2)):return False
    return True
tab=defaultdict(set)
adj=defaultdict(lambda:defaultdict(set))
p4=tuple(combinations(range(4),2));p5=tuple(combinations(range(5),2))
for perm in permutations(range(6)):
    if perm[0]>perm[-1]:continue
    E=set(tuple(sorted(e)) for e in zip(perm,perm[1:]))
    es=lambda ee:sum(1<<i for i,e in enumerate(ee) if e in E)
    tab[es(p5)].add(sum(1<<i for i in range(5) if (i,5) in E))
    if (4,5) in E:
        a,b=(sum(1<<i for i in range(4) if (i,j) in E) for j in (4,5))
        adj[es(p4)][a].add(b)
@lru_cache(None)
def cols(n):
    f=(1<<(1<<n))-1
    return tuple((f//((1<<(1<<i))+1))<<(1<<i) for i in range(n))
@lru_cache(None)
def ranges(n,S):
    u=[(1<<(1<<n))-1]
    for i in S:u=[x&~cols(n)[i] for x in u]+[x&cols(n)[i] for x in u]
    return u
def code(h,S,ee):
    return sum(1<<k for k,(i,j) in enumerate(ee) if h[S[i]]&(1<<S[j]))
def canon(C):return tuple(sorted(C))
def Qtriple(pair):return tuple(bits(31^pair))
def test(prof,reqpairs):
    h=seed
    for j,e in enumerate(reqpairs):
        h=add(h,mask(prof,e)|(1024 if j else 0))
    n=len(h);req=[(e,10+i) for i,e in enumerate(reqpairs)]
    print("profile",prof,"vacancy pairs",reqpairs,"preceding masks",[h[i]&((1<<i)-1) for i in range(10,n)])
    if not no6(h):
        print("  contains induced P6");return
    u=sum(1<<m for m in range(1<<n) if singleok(h,m,prof,req))
    for S in combinations(range(n),5):
        e=code(h,S,p5)
        for x in tab[e]:u&=~ranges(n,S)[x]
    pool=set(bits(u))
    # Independent exhaustive P6 test on a deterministic spread of masks.
    for m in range(0,1<<n,31):
        assert (m in pool)==(singleok(h,m,prof,req) and no6(add(h,m)))
    outside=tuple(sorted(pool))
    print("  admissible exterior masks:",len(pool))
    def span(S):
        return any(all(h[i]&(1<<j) for i in left for j in S if j not in left)
                   for t in (range(1,4) if len(S)==4 else (2,))
                   for left in combinations(S,t))
    ob=[]
    for k in (3,4,5):
        for S in combinations(range(n),k):
            U=sum(1<<i for i in S)
            if reduce(or_,(h[i]|(1<<i) for i in S))!=(1<<n)-1:continue
            if k>=4 and not span(S):continue
            if k==5 and all((h[i]|1<<i)&U==U for i in S):continue
            missing=u&~reduce(or_,(cols(n)[i] for i in S))
            ob.append((missing.bit_count(),k,S,missing))
    if ob:
        cnt,k,S,missing=min(ob)
        print("  least possible nondomination witnesses:",cnt,"set",S,"masks",list(bits(missing))[:8])
        if not cnt:return
    # Ignore all pairwise coexistence requirements: can this simpler game
    # already certify a loss? A named cop can stand anywhere in h.
    cl=[tuple(bits(h[i]|(1<<i))) for i in range(n)]
    N=[(x|(1<<i))|((u&cols(n)[i])<<n) for i,x in enumerate(h)]
    rel={m:u for m in outside}
    for S in combinations(range(n),4):
        for a,bads in adj[code(h,S,p4)].items():
            v=ranges(n,S)
            ban=reduce(or_,(v[b] for b in bads))
            for m in bits(u&v[a]):rel[m]&=~ban
    N += [(m|(rel[m]<<n)) if m in pool else 0 for m in range(1<<n)]
    allv=((1<<n)-1)|(u<<n)
    cc=list(combinations_with_replacement(range(n),3));ix={C:i for i,C in enumerate(cc)}
    T=[allv&~reduce(or_,(N[i] for i in C)) for C in cc]
    for C in combinations(range(5),3):
        e=31^sum(1<<i for i in C)
        # All named vertices after the ten seed vertices here have two Q
        # contacts; hence there are no extra private witnesses to compare.
        z=mask(prof,e)
        named=sum(1<<i for i in range(n) if h[i]&1023==z)
        fresh=sum(1<<(n+m) for m in outside if m&1023==z)
        T[ix[C]]&=named|fresh
    dest=[sorted({ix[canon(D)] for D in product(*(cl[i] for i in C))}) for C in cc]
    for step in range(10):
        empty=[C for C,v in zip(cc,T) if not v]
        lost=[(e,r) for e,r in req if not T[ix[Qtriple(e)]]&(1<<r)]
        if empty or lost:
            print("  T_"+str(step),"empty openings",len(empty),"first",empty[:4],"lost required states",lost)
            return
        if step==0:
            print("  T0 total states",sum(map(int.bit_count,T)))
        def dil(x):
            y=0
            for i in bits(x):y|=N[i]
            return y
        cache={x:dil(x) for x in set(T)}
        D=[cache[x] for x in T]
        new=[reduce(int.__and__,(D[j] for j in ds),v) for ds,v in zip(dest,T)]
        if new==T:break
        T=new
    print("  no loss in simplified game")
for pr in range(4):
    test(pr,(3,))
    test(pr,(3,5))
    test(pr,(3,12))
```
