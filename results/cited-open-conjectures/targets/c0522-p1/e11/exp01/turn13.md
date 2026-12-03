```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

# Test whether the surviving non-K4 ordinary profiles actually admit
# simultaneous witnesses AND full complementary-half closure. A fifth
# B-blind vertex makes W+B a bad half, so make its complement bad too.
# W=0..4; root ordinary rows 0..3; x=5; y=6; B=6..12.
# The other half induces K3 + K9 in G, with x in the K9.
V = range(24)
E = set(combinations(V,2))
W, B = tuple(range(5)), tuple(range(6,13))
x,y = 5,6
T, R = tuple(range(13,16)), tuple(range(16,24))
def edge(i,j):
    return min(i,j),max(i,j)
def mask(xs):
    return sum(1<<i for i in xs)
blocks = [(i,) for i in range(7)] + [B[1:],T,R]
cap = tuple(map(len,blocks))
def run(name,hw):
    H = set(hw) | {edge(i,b) for i,b in product(W,B)}
    H |= {(x,b) for b in B if b!=y}
    H |= {edge(i,j) for i,j in product(T,(x,)+R)}
    G = E-H
    hn = [{j for j in V if edge(i,j) in H} for i in V]
    allowed = [[False]*len(cap) for _ in cap]
    types = []
    for i,j in combinations_with_replacement(range(len(cap)),2):
        es = list(combinations(blocks[i],2) if i==j else product(blocks[i],blocks[j]))
        if es:
            flags = {edge(a,b) in G for a,b in es}
            assert len(flags)==1
            if flags=={True}:
                allowed[i][j]=allowed[j][i]=True
                types.append((i,j,len(es)))
    @cache
    def p(s):
        if not any(s):
            return 1
        i = next(i for i,t in enumerate(s) if t)
        a = list(s)
        a[i]-=1
        z=0
        for j,t in enumerate(a):
            if t and allowed[i][j]:
                a[j]-=1
                z += t*p(tuple(a))
                a[j]+=1
        return z

    halves=[]
    bad=fail=total=0
    failed_example=None
    for s in product(*(range(n+1) for n in cap)):
        if sum(s)!=12:
            continue
        r = tuple(n-t for n,t in zip(cap,s))
        m = prod(comb(n,t) for n,t in zip(cap,s))
        a,b = p(s),p(r)
        total+=m
        if not a:
            bad+=m
            if b:
                fail+=m
                if failed_example is None:
                    failed_example=(hex(mask(v for vs,k in zip(blocks,s) for v in vs[:k])),a,b)
        if a and b:
            halves.append((s,a,b))
    assert total == comb(24,12)
    print(name, "G edges, minimum degree, minimum/root H-codegrees:",
          len(G),23-max(map(len,hn)),min(len(hn[i]&hn[j]) for i,j in G),
          len(hn[x]&hn[y]))
    print("labeled halves, nonmatching, closure failures, first failure:",
          total,bad,fail,failed_example)
    hist=Counter()
    positive=[]
    ordinary_cert=[]
    for i,j,mult in types:
        ends = tuple(int(k==i)+int(k==j) for k in range(len(cap)))
        count=0
        first=None
        for s,a,b in halves:
            if s[i]<ends[i] or s[j]<ends[j]:
                continue
            r = tuple(t-d for t,d in zip(s,ends))
            if a!=p(r):
                continue
            count += prod(comb(n-d,t) for n,d,t in zip(cap,ends,r))
            if first is None:
                first=(hex(mask(v for vs,k in zip(blocks,s) for v in vs[:k])),a,p(r),b)
        hist[count]+=mult
        if count:
            positive.append((i,j,count))
        if (i<4 and j<4) or (i,j)==(x,y):
            ordinary_cert.append(((i,j),count,first))
    assert sum(hist.values())==len(G)
    print("forcing halves per edge -> multiplicity:",sorted(hist.items()))
    print("all positive block pairs (i,j,forcing halves per labeled edge):",positive)
    print("ordinary edges and xy: edge,witness count,(S,p,p_reduced,p_comp):",
          ordinary_cert,flush=True)

run("P3+isolate ordinary, B-blind fifth vertex sees both leaves in H",
    {(0,1),(1,2),(0,4),(2,4)})
run("P4 ordinary, B-blind fifth vertex sees one leaf in H",
    {(0,1),(1,2),(2,3),(3,4)})
run("P4 ordinary, B-blind fifth vertex sees both leaves in H",
    {(0,1),(1,2),(2,3),(3,4),(0,4)})

# Independently simplify the C4/C5 dispensability certificate: use the
# SAME three root matching edges on B-y for every half. Thus the four
# endpoints of the two M-heavy paths can include y, but no other member
# of B, whether or not the half contains B. No D=B assumption needed.
for Wc in [(0,1,2,3),(0,1,2,3,4)]:
    O=set(Wc)
    other=sorted(set(V)-O-set(B)-{x})
    cycle={edge(i,Wc[(k+1)%len(Wc)]) for k,i in enumerate(Wc)}
    H=cycle|{edge(i,b) for i,b in product(O,B)}|{(x,b) for b in B if b!=y}
    guaranteed={e for e in E-H if set(e)&O}|{(x,y)}
    u=0
    # Wc is H-saturated. x misses at most three of the exchangeable
    # remaining vertices, so it suffices to give it all three misses.
    def assign(a,b):
        return edge(u,a) in guaranteed and (b in O or b==y or b not in other[:3])
    categories=Counter()
    for ep in combinations(sorted(set(V)-(set(B)-{y})-{u,x}),4):
        for k in range(1,4):
            path1=(ep[0],ep[k])
            path2=tuple(i for i in ep if i not in path1)
            if any(assign(a,b) or assign(b,a) for a,b in (path1,path2)):
                how="single"
            elif any(assign(a,b) and edge(*tuple(i for i in ep if i not in (a,b))) in guaranteed
                     for a,b in product(ep,repeat=2) if a!=b):
                how="double only"
            else:
                how="unresolved"
            categories[y in ep,how]+=1
    print("one fixed B-y matching, C%d: (y among endpoints, outcome) -> count" % len(Wc),
          sorted(categories.items()))
    assert sum(categories.values())==3*comb(16,4)
```
