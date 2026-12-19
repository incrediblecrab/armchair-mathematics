```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
V = range(40)
pat = (0,9,1,8,2,7,3,6,4,5)

# Both arcs occupied. Write their common cliques K1,K2. Call a
# noncommon vertex good if it sees both cliques in blue. On its own
# arc it sees common vertices ONLY earlier or ONLY later: if it saw
# q<x<q', then a,q,x,q',b,a would be a blue perimeter.
#
# A later-seeing vertex on arc a->b is red to a. Two such vertices
# y<z are red-adjacent: otherwise y,z,q,b,k,y is blue, using q>z
# in their own clique and a neighbor k of y in the opposite clique.
# The reflected assertions hold for earlier-seeing vertices.
# Across the arcs, a later-seer x on a->b and an earlier-seer y on
# b->a are red-adjacent: x,q,b,k,y,x is a blue perimeter. Hence
# those two classes together with a are ONE red clique; the other
# two classes together with b form a second. At most 16 are good.
#
# Validate each local implication directly from the five sorted
# perimeter edges; no cyclic permutation of a red test is used.
def cycle(es, cyc):
    t = sorted(cyc)
    return all(tuple(sorted((t[i-1],t[i]))) in es for i in range(5))
def check(seq, required, five):
    idx = {x:i for i,x in enumerate(seq)}
    es = {tuple(sorted((idx[x],idx[y]))) for x,y in required}
    assert [x for x in seq if x in five] == list(five)
    assert cycle(es,[idx[x] for x in five])
check("aqxrb", ["aq","qx","xr","rb","ba"], "aqxrb")
check("axqbk", ["ax","xq","qb","bk","ka"], "axqbk")
check("ayzqbk", ["yz","zq","qb","bk","ky"], "yzqbk")
check("axqbky", ["xq","qb","bk","ky","yx"], "xqbky")

# An exceptional vertex misses an entire common clique in blue.
# For p=7,8,9 enumerate exactly which gap words of m exceptions can
# coexist with a red K_p to which they are entirely red. Only edges
# among the exceptions remain variable. We need m<=8 for this sweep.
# All equal gap entries retain their original linear order.
def layout(p, gaps):
    seq = []
    for g in range(p+1):
        seq.extend(i for i,h in enumerate(gaps) if h==g)
        if g<p: seq.append(-g-1)
    return seq

@lru_cache(None)
def on_ten(zpos):
    # Return the two red clauses after dropping all already-red
    # clique-incident edges. Endpoints here are ranks among exceptions.
    d = {v:i for i,v in enumerate(zpos)}
    out=[]
    for rev in (0,1):
        t = [9-i if rev else i for i in pat]
        out.append(tuple(tuple(sorted((d[i],d[j])))
                         for i,j in zip(t,t[1:]) if i in d and j in d))
    return out

@lru_cache(None)
def usable(p,gaps):
    m=len(gaps)
    seq=layout(p,gaps)
    e={ij:k for k,ij in enumerate(combinations(range(m),2),1)}
    if p+m<10 and m<5: return True
    neg=[]
    for t in combinations(range(m),5):
        neg.append([-e[tuple(sorted((t[i-1],t[i])))] for i in range(5)])
    pos=set()
    # If K+Z' is order ten, the first red tests are the most restrictive.
    for nz in range(max(0,10-p),min(10,m)+1):
        for zz in combinations(range(m),nz):
            for kk in combinations(range(1,p+1),10-nz):
                vs=set(zz)|{-i for i in kk}
                t=[x for x in seq if x in vs]
                zp=tuple(i for i,x in enumerate(t) if x>=0)
                for pattern in on_ten(zp):
                    if not pattern: return False
                    pos.add(tuple(sorted(e[zz[i],zz[j]] for i,j in pattern)))
    with Minisat22(bootstrap_with=neg) as s:
        for cl in pos: s.add_clause(cl)
        return s.solve()

@lru_cache(None)
def goodwords(p,m):
    if not m: return ((),)
    prev=set(goodwords(p,m-1))
    out=[]
    for pre in sorted(prev):
        for g in range(pre[-1] if pre else 0,p+1):
            t=pre+(g,)
            if not all(t[:i]+t[i+1:] in prev for i in range(m-1)): continue
            if usable(p,t): out.append(t)
    return tuple(out)

for p in (9,8,7):
    print("red common clique",p,"feasible all-red-to-clique gap words by m=0..8:",
          [len(goodwords(p,m)) for m in range(9)],flush=True)
assert len(goodwords(9,1))==0
assert all(g==tuple([4]*len(g)) for m in (3,4) for g in goodwords(8,m))

def admiss(u,v,p,q):
    return (p<=v-u-1 and q<=39-v+u and 10<=p+q<=18
            and (not p*q or max(p,q)<=9))
def extok(u,v,arc):
    t=sorted(arc)
    return any(39-j+(u<=j)+(v<=j)<=27 and i+(u>=i)+(v>=i)<=27
               for k,i in enumerate(t) for j in t[k+8:])

branches=set()
prior=set()
for u,v in combinations(V,2):
    if (u,v)>(39-v,39-u): continue
    L=list(range(u+1,v)); D=list(range(v+1,40))+list(range(u))
    el,ed=extok(u,v,L),extok(u,v,D)
    for p,q in ((p,q) for p in range(19) for q in range(19)):
        if not admiss(u,v,p,q): continue
        key=(u,v,p,q); branches.add(key)
        if ((not el and ((p==9 and q) or p>=17)) or
            (not ed and ((q==9 and p) or q>=17)) or
            (p==18 and len(L)==18) or (q==18 and len(D)==18) or
            (p==9 and q in (8,9) and len(D)>q+16+(4 if q==8 else 0)) or
            (q==9 and p in (8,9) and len(L)>p+16+(4 if p==8 else 0))):
            prior.add(key)
for u,v in ((3,33),(4,34)):
    prior.update((u,v,q,9) for q in range(1,8))
prior.update((4,14,9,q) for q in range(1,8))
prior.update((5,15,9,q) for q in range(1,7))
assert (len(branches),len(prior))==(16760,257)

# A subword consisting of K_p and m assigned exceptions can be split
# at the two absolute anchor positions in these ways. Neither clique
# may use the other arc. No restriction is placed on unspecified edges.
@lru_cache(None)
def profiles(p,m,inside):
    out=set()
    for gaps in goodwords(p,m):
        seq=layout(p,gaps); n=len(seq)
        for i in range(n+1):
            for j in range(i,n+1):
                if inside:
                    if any(x<0 for x in seq[:i]+seq[j:]): continue
                else:
                    if any(x<0 for x in seq[i:j]): continue
                out.add((i,j-i,n-j))
    return tuple(sorted(out))

@lru_cache(None)
def joined(p,q,need):
    out=set()
    for i in range(need+1):
        for a,b,c in profiles(p,i,True):
            for x,y,z in profiles(q,need-i,False):
                out.add((a+x,b+y,c+z))
    return tuple(out)

newtest=set()
by=Counter(); oldby=Counter()
for key in sorted(branches):
    u,v,p,q=key
    if min(p,q)<7: continue
    # Select exactly "need" distinct bad vertices, assign each to ONE
    # missed clique, even if it misses both. The two selected subwords
    # are disjoint, so their occupancies add within the three runs.
    need=38-p-q-16
    poss=joined(p,q,need)
    if not any(a<=u and b<=v-u-1 and c<=39-v for a,b,c in poss):
        newtest.add(key); by[p,q]+=1
        if key in prior: oldby[p,q]+=1
print("exact two-arc branch exclusions by (p,q): excluded / total / already known",
      [(s,by[s],sum(k[2:]==s for k in branches),oldby[s])
       for s in sorted(by)],flush=True)
print("new",len(newtest-prior),"cumulative",len(newtest|prior),"of",len(branches),
      "elapsed",round(monotonic()-start,2),flush=True)
```
