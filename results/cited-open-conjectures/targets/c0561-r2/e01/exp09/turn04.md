```python
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from time import monotonic

# Can a failed three-rank switch be REPAIRED by deleting whole profiles?
# At d=m-1, search every subfamily of each switch that has the pair symmetry,
# not just the maximal switch. Budget is the exact surplus minus one.
stop = monotonic() + 270

def repair_switches(m):
    K = m
    bound = comb(2*m,m-1)
    H = [(m-l-r-f,l,r,f) for f in range(m+1) for l in range(m-f+1)
         for r in range(m-f-l+1) if abs(l+r+2*f-m)<=1]
    ix = {h:i for i,h in enumerate(H)}
    bit = [1<<i for i in range(len(H))]
    wt = [comb(m,e)*comb(m-e,l)*comb(m-e-l,r) for e,l,r,f in H]
    lo,mid,hi = [[i for i,(e,l,r,f) in enumerate(H) if l+r+2*f==k]
                 for k in (m-1,m,m+1)]
    center = sum(bit[i] for i in mid)
    assert sum(wt[i] for i in mid)==comb(2*m,m)
    @lru_cache(maxsize=100000)
    def cost(M):
        if not M:
            return 0
        z = M & -M
        return wt[z.bit_length()-1]+cost(M^z)

    def neighbors(i,up):
        h = H[i]
        for x,y in ((0,1),(0,2),(1,3),(2,3)):
            if not up:
                x,y = y,x
            if h[x]:
                g = list(h)
                g[x] -= 1
                g[y] += 1
                yield ix[tuple(g)]
    upper = {i:sum(bit[j] for j in neighbors(i,True)) for i in lo}
    upper2 = {i:sum(bit[j] for j in {k for a in neighbors(i,True)
                                      for k in neighbors(a,True)}) for i in lo}
    lower = {i:sum(bit[j] for j in neighbors(i,False)) for i in hi}
    def family(low,high):
        if any(upper2[i]&sum(bit[j] for j in high) for i in low):
            return None
        blocked = 0
        for i in low:
            blocked |= upper[i]
        for j in high:
            blocked |= lower[j]
        return sum(bit[i] for i in low+high) | (center & ~blocked)

    # Hall inequalities on the four complete states. Supply group g has
    # allowed-state mask S_g. For every T, sum_{S_g subset T} v_g <= h(T).
    supports = (1,2,4,8,5,10,3,12,15)
    hall = []
    for T in range(1,15):
        J = [i for i in range(4) if T>>i&1]
        groups = [g for g,S in enumerate(supports) if S&T==S]
        demand = [sum(h[i] for i in J) for h in H]
        masks = [sum(bit[i] for i,z in enumerate(demand) if z>=a)
                 for a in range(m+1)]
        hall.append((groups,masks))

    @lru_cache(None)
    def refs(b,L,R):
        D = {}
        for e in range(b+1):
            for l in range(b-e+1):
                for r in range(b-e-l+1):
                    f = b-e-l-r
                    for x in range(L+1):
                        for y in range(R+1):
                            v = (e,l,r,f,L-x,x,R-y,y,m-b-L-R)
                            M = (1<<len(H))-1
                            for groups,masks in hall:
                                M &= masks[sum(v[g] for g in groups)]
                            D[M] = v
        return D

    shapes = [(b,L,K-2*b-L) for b in range(K//2+1)
              for L in range(K-2*b+1)]
    shapes.sort(key=lambda t:(abs(t[1]-t[2]),abs(t[0]-m//5),t))
    def minimal(cuts):
        a = []
        for u in sorted(set(cuts),key=int.bit_count):
            if not any((v&u)==v for v in a):
                a.append(u)
        return a

    def repair(F, describe=False):
        budget = cost(F)-bound-1
        assert budget>=0
        heavy = F & sum(bit[i] for i,w in enumerate(wt) if w>budget)
        choices = []
        for sh in shapes:
            D = refs(*sh)
            cuts = set()
            for M in D:
                if M&heavy:
                    continue
                z = M&F
                if not z:
                    break
                if cost(z)<=budget:
                    cuts.add(z)
            else:
                if not cuts:
                    if describe:
                        c,v = min((cost(M&F),v) for M,v in D.items())
                        print("single-shape certificate: m,size,bound,shape,"
                              "minimum orbit-deletion cost,attaining word",
                              m,cost(F),bound,sh,c,v,flush=True)
                    return "one-shape"
                choices.append(minimal(cuts))
        # For each still-shattered shape, at least one listed cut must
        # be contained in the deletion. Overlapping cuts cost only once.
        deadline = min(stop,monotonic()+3)
        seen = set()
        def visit(deleted):
            if deleted in seen:
                return None
            if monotonic()>deadline:
                raise TimeoutError
            seen.add(deleted)
            best = None
            key = None
            for cuts in choices:
                if any(c&deleted==c for c in cuts):
                    continue
                viable = minimal(deleted|c for c in cuts if cost(deleted|c)<=budget)
                if not viable:
                    return None
                k = (len(viable),-min(cost(a) for a in viable))
                if key is None or k<key:
                    best,key = viable,k
            if best is None:
                return F & ~deleted
            for child in sorted(best,key=cost):
                ans = visit(child)
                if ans is not None:
                    return ans
            return None
        try:
            ans = visit(0)
        except TimeoutError:
            return "unresolved"
        if describe:
            print("joint repair search: m,size,bound,active shapes,nodes",
                  m,cost(F),bound,len(choices),len(seen),flush=True)
        if ans is None:
            return "joint"
        selected = [H[i] for i in range(len(H)) if ans&bit[i]]
        assert cost(ans)>bound
        assert not any(a!=b and a[0]>=b[0] and a[3]<=b[3] and
                       a[1]+a[3]<=b[1]+b[3] and a[2]+a[3]<=b[2]+b[3]
                       for a in selected for b in selected)
        print("COUNTEREXAMPLE m,d,size,bound,profiles",m,m-1,cost(ans),bound,
              selected,flush=True)
        print("missing nine-word vector for each (both,left,right)",
              [(sh,next(v for M,v in refs(*sh).items() if not (M&ans)))
               for sh in shapes],flush=True)
        return "found"

    seen = set()
    counts = Counter()
    # First try the explicitly difficult switch and its continuation.
    score = [(m-2)*f-r for e,l,r,f in H]
    b0 = ((m+1)//2)*(m-2)
    F = family([i for i in lo if score[i]<=0],[i for i in hi if score[i]>=b0])
    if F is not None and cost(F)>bound:
        result = repair(F,True)
        seen.add(F)
        counts[result] += 1
        if result=="found":
            return True

    critical = sorted({Fraction(H[i][2]-H[j][2],H[j][3]-H[i][3])
                       for layer in (lo,hi) for i,j in combinations(layer,2)
                       if H[i][3]!=H[j][3]})
    slopes = ([critical[0]-1]+
              [Fraction(x.numerator+y.numerator,x.denominator+y.denominator)
               for x,y in zip(critical,critical[1:])]+[critical[-1]+1])
    for slope in slopes:
        for sign in (-1,1):
            p,q = sign*slope.denominator,sign*slope.numerator
            score = [p*r+q*f for e,l,r,f in H]
            prefixes = [(0,0,0,0)]
            mask = shadow = shadow2 = size = 0
            for i in sorted(lo,key=score.__getitem__):
                mask |= bit[i]
                shadow |= upper[i]
                shadow2 |= upper2[i]
                size += wt[i]
                prefixes.append((mask,shadow,shadow2,size))
            high = forbidden = highsize = 0
            for j in [None]+sorted(hi,key=score.__getitem__,reverse=True):
                if j is not None:
                    high |= bit[j]
                    forbidden |= lower[j]
                    highsize += wt[j]
                for low,shadow,shadow2,lowsize in prefixes:
                    if shadow2 & high:
                        continue
                    remaining = center & ~(shadow|forbidden)
                    if lowsize+highsize+cost(remaining)<=bound:
                        continue
                    F = low|high|remaining
                    if F in seen:
                        continue
                    if monotonic()>stop:
                        print("PARTIAL m",m,"distinct size-eligible templates",
                              dict(counts),flush=True)
                        return False
                    seen.add(F)
                    result = repair(F)
                    counts[result] += 1
                    if result=="found":
                        return True
    print("COMPLETE m",m,"distinct size-eligible templates, including one-sided",
          dict(counts),flush=True)
    cost.cache_clear()
    refs.cache_clear()
    return False

for m in (12,11,10,9,8,7,6,5,13,14,15,16,17,18):
    if monotonic()>stop or repair_switches(m):
        break
```
