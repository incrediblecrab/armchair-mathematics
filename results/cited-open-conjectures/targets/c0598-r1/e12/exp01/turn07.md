```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

edges = tuple(combinations(range(5), 2))
def seed(m):
    g = [0]*12
    E = [(v,v+1) for v in range(6)]
    E += [(j,7+i) for i in range(5) for j in (i,6)]
    E += [(7+i,7+j) for h,(i,j) in enumerate(edges) if m>>h&1]
    for i,j in E:
        g[i] |= 1<<j
        g[j] |= 1<<i
    return tuple(g)

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s ^= b
def extend(g,t):
    return tuple(a|((t>>i&1)<<len(g)) for i,a in enumerate(g))+(t,)
W = tuple((tuple(j for j in range(6) if j!=i), 7+i if i<5 else 6) for i in range(6))

# Identify masks giving *identical joint branch problems*, not just
# isomorphic bare graphs. The union of the cop supports is an induced P6,
# so identity and reversal exhaust its possible relabellings. Its six
# five-vertex subsets distinguish all six corresponding robber vertices.
exits = (7,8,9,10,11,6)
pi = tuple(5-i for i in range(6)) + tuple(exits[5-exits.index(i)] for i in range(6,12))
def perm(s):
    return sum(1<<pi[i] for i in bits(s))
assert sorted(pi)==list(range(12))
assert set((tuple(sorted(pi[x] for x in C)),pi[r]) for C,r in W)==set(W)
bygraph={seed(m):m for m in range(1024)}
reverse={}
for g,m in bygraph.items():
    h=[0]*12
    for i in range(12): h[pi[i]]=perm(g[i])
    if tuple(h) in bygraph:
        j=bygraph[tuple(h)]
        assert all((g[i]>>k&1)==(seed(j)[pi[i]]>>pi[k]&1) for i in range(12) for k in range(12))
        reverse[m]=j

rootopen_before = set(map(int,"""27 31 37 38 39 47 54 55 63 74 75 79 90 91 95 100 103 107 110 111 116 118 119 123 126 127 165 166 167 175 182 183 191 228 238 239 244 246 247 254 255 265 267 269 271 310 319 328 329 330 331 333 335 344 346 347 351 358 363 364 365 366 367 374 375 379 380 382 383 393 397 399 438 447 456 457 461 463 486 492 493 494 495 502 503 508 510 511 514 523 527 530 531 539 543 571 575 576 579 586 587 591 592 594 595 602 603 607 611 619 622 623 627 635 638 639 777 779 781 783 786 787 795 799 809 813 815 827 831 834 835 840 841 842 843 845 847 850 851 856 858 859 863 867 873 875 876 877 878 879 883 891 892 894 895 905 909 911 937 941 943 959 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023""".split()))
closed73=set(map(int,"""27 31 37 38 39 54 55 63 90 91 100 103 107 110 116 118 165 166 167 182 183 191 244 246 265 267 271 310 328 330 344 347 358 374 399 438 486 502 514 523 527 530 531 571 575 576 579 587 592 594 595 611 619 627 777 779 781 783 786 787 809 834 835 840 842 850 851 856 873 883 905 909 911""".split()))
open101=rootopen_before-closed73
assert len(rootopen_before)==174 and len(closed73)==73 and len(open101)==101
new={m:reverse[m] for m in sorted(open101) if m in reverse and reverse[m] not in open101}
unresolved=open101-new.keys()
print("state-preserving permutation",pi,"additional closure -> replayed mask",new)
print("remaining count",len(unresolved),"representatives up to full state isomorphism",
      len({min(m,reverse.get(m,m)) for m in unresolved}))
print("remaining",sorted(unresolved),flush=True)

# Find a small multi-round certificate for mask 23, distinct from the
# one-round direct-pair example. Independently search each rejected graph
# for its actual ordered P8, checking all 28 pair incidences.
def path(g):
    def dfs(p,v,z):
        if len(p)==8:return p
        for w in bits(z&g[v]):
            q=dfs(p+(w,),w,z&~(g[v]|(1<<w)))
            if q:return q
    for v in range(len(g)):
        p=dfs((v,),v,((1<<len(g))-1)^(1<<v))
        if p:
            assert len(set(p))==8 and all((g[p[i]]>>p[j]&1)==int(j==i+1) for i in range(8) for j in range(i+1,8))
            return p

g=seed(23)
assert path(g) is None
@lru_cache(None)
def single(a):return path(extend(g,a))
@lru_cache(None)
def paired(a,b,e):
    return path(extend(extend(g,a),b|(e<<12)))
def compatible(a,b):
    if a==b:return True
    if a>b:a,b=b,a
    return not paired(a,b,0) or not paired(a,b,1)

N=[x|1<<v for v,x in enumerate(g)]
M={}
for C,r in W:
    for D in product(*(tuple(bits(N[x])) for x in C)):
        s=0;esc=N[r]
        for x in D:s|=1<<x;esc&=~N[x]
        if not esc:M.setdefault((r,s),(C,D))
dom={}
for r,s in M:
    z=4095^((1<<r)|s); t=z; A=[]
    while True:
        a=t|(1<<r)
        if not single(a):A.append(a)
        if not t:break
        t=(t-1)&z
    dom[r,s]=frozenset(A)
keys=[]; seen=set()
for k in sorted(dom,key=lambda k:(len(dom[k]),k)):
    v=dom[k]
    if v in seen:continue
    seen.add(v)
    if not any(dom[h]<=v for h in keys):keys.append(k)
U=set.union(set(),*(set(dom[k]) for k in keys))
# Test every initial domain pair for a support. An untested larger domain
# contains a tested minimal one, so testing minimal pairs suffices.
assert all(any(compatible(a,b) for a in dom[k] for b in dom[h]) for k,h in combinations(keys,2))
# Score an explanation by actual number of two-edge incompatibilities,
# counting repeated subproofs separately for this small-core search.
live=U.copy(); reasons={}; cost={}; rounds=[]
while all(live&dom[k] for k in keys):
    bad={}
    for a in sorted(live):
        best=None
        for k in keys:
            if any(compatible(a,b) for b in live&dom[k]):continue
            children=tuple(sorted(b for b in dom[k] if compatible(a,b)))
            assert all(b in reasons for b in children)
            score=len(dom[k])-len(children)+sum(cost[b] for b in children)
            t=(score,len(dom[k]),k,children)
            if best is None or t<best:best=t
        if best:bad[a]=best
    assert bad
    live-=bad.keys()
    rounds.append(len(bad))
    for a,(score,sz,k,children) in bad.items():reasons[a]=(k,children);cost[a]=score
k=min((k for k in keys if not dom[k]&live),key=lambda k:(sum(cost[a] for a in dom[k]),len(dom[k]),k))
needed={}; pairs=set()
def explain(a):
    if a in needed:return
    h,children=reasons[a]
    needed[a]=(h,children)
    for b in dom[h]:
        if b in children:explain(b)
        else:
            assert a!=b
            v=tuple(sorted((a,b)))
            assert paired(*v,0) and paired(*v,1)
            pairs.add(v)
for a in dom[k]:explain(a)
moves={k}|{h for h,ch in needed.values()}
print("mask 23 uniform-round deletions",rounds,"pairwise-compatible initial minimal domains",len(keys),
      "certificate moves / deletions / incompatible pairs",len(moves),len(needed),len(pairs))
for h in sorted(moves):
    print("move",h,"(C, labelled destinations)",M[h],"initial domain",sorted(dom[h]))
print("empty target",k)
for a,(h,ch) in sorted(needed.items()):print("reject",a,"using",h,"compatible partners already rejected",ch)
```
