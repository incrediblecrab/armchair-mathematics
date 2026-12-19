```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic

# Same nine-row ribbons, now with mu_9=q>0, with no bound on width
# deficit or area. Removing q determinant columns gives kappa=mu-q*1
# and disjoint skew rows of lengths a_i-q. Thus at EVERY stretch this
# is the ordinary Kostka number K_(M*kappa,M*alpha), alpha=sort(a-q).
# Conversely every such Kostka number is realized by taking q=1.
start = monotonic()

def shape(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))

def weight(g,d):
    k = shape(g)
    D = (0,)+tuple(d)+(0,)
    return tuple(x+D[i]-D[i+1] for i,x in enumerate(k))

@cache
def K4(k, w):
    # Clip only at 4. Remove the horizontal strip of the largest letter.
    k = tuple(x for x in k if x)
    w = tuple(x for x in w if x)
    if not w:
        return int(not k)
    if min(w)<0 or len(k)>len(w) or sum(k)!=sum(w):
        return 0
    if any(sum(k[:i])<sum(w[:i]) for i in range(1,len(w))):
        return 0
    if len(w)==1:
        return 1
    gap = tuple(k[i]-(k[i+1] if i+1<len(k) else 0) for i in range(len(k)))
    def remove(i,left,small):
        if i==len(k):
            return K4(small,w[:-1]) if left==0 else 0
        count = 0
        for z in range(max(0,left-sum(gap[i+1:])),min(gap[i],left)+1):
            count += remove(i+1,left-z,small+(k[i]-z,))
            if count>=4:
                return 4
        return count
    return remove(0,w[-1],())

def multiplicity(g,d):
    return K4(shape(g),tuple(sorted(weight(g,d),reverse=True)))

def screen(r,S):
    m = r-1
    gmin = tuple(int(i in S) for i in range(m))
    ones = (1,)*m
    # Monotone witness: increasing g at fixed d inserts the canonical
    # tableau for the shape difference (Cartan addition). Increasing d
    # to a DOMINANT target weight cannot reduce multiplicity: the sorted
    # intermediate weight dominates the target, so apply root strings.
    if multiplicity(gmin,ones)>=4:
        return 1,0,None

    # Universal finite caps for Pareto-minimal primitive pairs. From an
    # actual SSYT keep ONE copy of each distinct column. For every proper
    # letter subset I, sum_C(min(|C|,|I|)-|C intersect I|) was positive
    # and remains positive. Thus sorting the new weight leaves ALL prefix
    # deficits positive, preserves the shape gap support, and only reduces
    # the original g and d componentwise.
    G0 = tuple(comb(r,i+1) if i in S else 0 for i in range(m))
    D0 = tuple(sum(G0[j]*min(i+1,r-i-1,j+1,r-j-1) for j in S)
               for i in range(m))

    @cache
    def feasible(G,D):
        # A dominant weight requires 2*d_i-d_(i-1)-d_(i+1) <= g_i.
        # With finite upper bounds, downward integer relaxation computes
        # the greatest feasible deficit vector or proves some d_i <= 0.
        if any(u<v for u,v in zip(G,gmin)) or min(D)<1:
            return False
        u = [0,*D,0]
        while True:
            changed = False
            for i in range(1,r):
                v = (u[i-1]+u[i+1]+G[i-1])//2
                if v<u[i]:
                    if v<1:
                        return False
                    changed = True
                    u[i]=v
            if not changed:
                return True

    todo = [(G0,D0)]
    visited, seeds = set(), []
    nboxes = 0
    while todo:
        G,D = todo.pop()
        if (G,D) in visited:
            continue
        visited.add((G,D))
        if not feasible(G,D):
            continue
        nboxes += 1
        box = G+D
        witness = next((p for p in seeds if all(x<=y for x,y in zip(p,box))),None)
        if witness is None:
            v = list(box)
            for i,lower in enumerate(gmin+ones):
                lo,hi = lower,v[i]
                while lo<hi:
                    mid = (lo+hi)//2
                    v[i]=mid
                    if feasible(tuple(v[:m]),tuple(v[m:])):
                        hi=mid
                    else:
                        lo=mid+1
                v[i]=lo
            g,d = tuple(v[:m]),tuple(v[m:])
            w = weight(g,d)
            assert all(x>=y for x,y in zip(w,w[1:])) and min(w)>=0
            c = multiplicity(g,d)
            if c<4:
                return len(seeds),nboxes,(shape(g),w,c,g,d)
            witness = tuple(v)
            seeds.append(witness)
        # Exact complement of the upward orthant in this box. Overlap
        # between child boxes is harmless; no SAT/LP tolerances are used.
        for i,(z,lower) in enumerate(zip(witness,gmin+ones)):
            if z>lower:
                sub = box[:i]+(z-1,)+box[i+1:]
                todo.append((sub[:m],sub[m:]))
    return len(seeds),nboxes,None

for r in range(4,10):
    stats = Counter()
    largest = (0,None)
    for k in range(2,r):
        for S in combinations(range(r-1),k):
            # For rank four the two-gap cases have planar GT fibers.
            # Rectangles (one gap) are already the paper's Theorem B.
            if r==4 and k==2:
                continue
            n,b,bad = screen(r,S)
            stats["supports"]+=1
            stats["seed_witnesses"]+=n
            stats["feasible_boxes"]+=b
            if b==0:
                stats["all_one_deficit_shortcuts"]+=1
            if n>largest[0]:
                largest=(n,tuple(i+1 for i in S))
            if bad is not None:
                kap,w,c,g,d=bad
                mu=tuple(x+1 for x in kap+(0,)*(9-r))
                a=tuple(x+1 for x in w+(0,)*(9-r))
                lam=tuple(sum(y-1 for y in a[i+1:]) for i in range(9))
                nu=tuple(x+y for x,y in zip(lam,a))
                print("small primitive multiplicity",bad,"ribbon a,lambda,mu,nu",a,lam,mu,nu,flush=True)
                raise SystemExit
            if monotonic()-start>250:
                print("partial rank",r,"last support",S,dict(stats),flush=True)
                raise SystemExit
    print("primitive rank",r,dict(stats),"largest seed count and support",largest,
          "seconds",round(monotonic()-start,1),flush=True)
```
