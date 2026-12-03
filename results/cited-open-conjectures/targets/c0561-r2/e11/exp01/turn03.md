```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic

# Size-109 search. Relax only the member oracle: if B has at least 126-h
# members in rank 4, retain exactly 126-h of them as C. Adding members
# can only disable bonus modes. Complementation covers dominant rank 5.
# No restriction on the other members of B or on which rank-4 sets survive.
q, cutoff = 109, 31752 - 252*109
R = int.bit_count
L = [a for a in range(512) if R(a) == 4]
bit = {a: 1 << j for j,a in enumerate(L)}
triples = [s for s in range(512) if R(s) == 3]
stars = {t: sum(bit[a] for a in L if a&t == t) for t in triples}
incident = [[j for j,t in enumerate(triples) if a&t == t] for a in L]
empty4 = [(bit[s], sum(bit[a] for a in L if not (a&s))) for s in L]
weights = [0,224,189,144,84]

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def kk(h,r):
    # Kruskal-Katona: maximum number of (r+1)-cliques in h r-sets.
    ans = 0
    for i in range(r,0,-1):
        if not h:
            break
        a = i
        while comb(a+1,i) <= h:
            a += 1
        h -= comb(a,i)
        ans += comb(a,i+1)
    return ans

def run(h, seconds):
    deadline = monotonic()+seconds
    rare = []
    for s in range(1,512):
        i = R(s)
        if i > 4:
            continue
        for t in subs(s):
            j = R(t)
            if (i,j) in ((4,4),(4,3),(4,0),(3,3)):
                continue
            f = sum(bit[a] for a in L if a&s == t)
            if R(f) <= h:
                # A four-probe outside C is already paid 84, not 84 twice.
                rare.append((s,bit.get(s,0),f,weights[i],(i,j)))
    # Every hole pays 84, as its own full trace is missing. For a selected
    # S, the 42-mode is impossible. A (4,0) mode requires a 5-clique of
    # holes; a (3,3) mode requires a 6-clique of complemented holes.
    # For each triple, if d of its six extensions are holes, its combined
    # (3,3) and (4,3) reward is at most 0,84,144 for d<=4,d=5,d=6.
    # For d=5 only the sole surviving extension can collect this bonus.
    clique5, full3 = kk(h,4), kk(h,5)
    common0 = 84*h + 84*clique5 + (336*h + 216*full3)//5
    seen = set()
    counts = Counter()
    open_example = None
    peak_pruned = -1
    root_types = Counter(m[-1] for m in rare)

    def visit(H, parent):
        nonlocal open_example, peak_pruned
        if H in seen:
            return
        seen.add(H)
        if len(seen)%32 == 1 and monotonic()>deadline:
            raise TimeoutError
        k = h-R(H)
        active = []
        already, poss = {}, {}
        extra = set()
        for m in parent:
            s,sbit,f,w,typ = m
            if H&sbit:
                continue
            g = f & ~H
            if R(g)>k:
                continue
            active.append(m)
            poss[s] = w
            if not g:
                already[s] = w
            else:
                extra.add(g)
        rareUB = sum(poss.values())
        common = common0
        if common+rareUB > cutoff and H:
            # Exact separated dual for threshold rewards on triples:
            # charge the residual reward uniformly to additional holes in
            # that triple's star; the member oracle takes k largest charges.
            # Scale by 60, divisible by every possible residual star size.
            prices = []
            zsum = ind = 0
            for t in triples:
                d = R(H & stars[t])
                z = 144 if d==6 else 84 if d==5 else 0
                zsum += z
                ind += 144 if d+k>=6 else 84 if d+k>=5 else 0
                p = 0
                for threshold,w in ((5,84),(6,144)):
                    if d < threshold <= d+k:
                        p = max(p,60*(w-z)//(threshold-d))
                prices.append(p)
            charges = sorted((sum(prices[j] for j in js)
                              for a,js in zip(L,incident) if not H&bit[a]),reverse=True)
            triUB = min(ind,zsum+sum(charges[:k])//60,
                        (336*h+216*full3)//5)
            empUB = min(clique5,sum(not (H&sb) and R(f & ~H)<=k
                                    for sb,f in empty4))
            common = 84*h + 84*empUB + triUB
        ub = common+rareUB
        if ub <= cutoff:
            counts["dual prune"] += 1
            peak_pruned = max(peak_pruned,ub)
            return
        if common+sum(already.values()) > cutoff:
            # This relaxation cannot yet force another rare mode. Do not
            # prune or report a candidate from this bound.
            counts["unresolved"] += 1
            if open_example is None:
                open_example = ([a for a in L if bit[a]&H],k,common,
                                sum(already.values()),rareUB)
            return
        # A violating completion must realize an additional rare mode.
        # At H=0 all modes of each (|S|,|T|) type are conjugate under S9.
        if not H:
            reps = {}
            for m in active:
                reps.setdefault(m[-1],m[2])
            branches = reps.values()
        else:
            minimal = []
            for g in sorted(extra,key=lambda x:(R(x),x)):
                if not any((g&p)==p for p in minimal):
                    minimal.append(g)
            branches = minimal
        for g in branches:
            visit(H|g,active)

    timeout = False
    try:
        visit(0,rare)
    except TimeoutError:
        timeout = True
    closed = not timeout and not counts["unresolved"]
    print("dominant rank count >=",126-h,"holes",h,
          "root rare mode types",dict(root_types),"root common UB",common0,
          "5-clique/complete-triple bounds",(clique5,full3),
          "nodes",len(seen),"counts",dict(counts),
          "largest pruned bonus UB",peak_pruned,
          "status","excluded" if closed else "timeout" if timeout else "open",
          "first open (forced hole masks, remaining holes, common UB, achieved rare, possible rare)",
          open_example,flush=True)

# The 11-missing-four cut holds automatically on these relaxed families:
# all h absent four-sets are missing their full trace. No floating bounds.
for h in (18,19,20):
    run(h,88)
```
