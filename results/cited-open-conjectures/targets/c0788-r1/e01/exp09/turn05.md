```python
from itertools import product
from math import gcd, comb
from time import monotonic
import numpy as np

# Remove the progression restriction as an upper-bound test: if even arbitrary
# n reflection pairs cannot give a counterexample, neither AP construction can.
# z=(1,0) covers every z outside 2G by a basis change modulo 2 and translation.
class Budget(Exception):
    pass

def search(n, deadline):
    W, N = 2*n, 2*n*n
    G = list(product(range(n), repeat=2))
    def mate(x,y):
        return ((1-x)%n, -y%n)
    reps = [(x,y) for x,y in G if (x,y) < mate(x,y)]
    pid = {q:i for i,(x,y) in enumerate(reps) for q in ((x,y),mate(x,y))}
    M = len(reps)
    deltas = [((2*x-1)%W,y) for x,y in reps]
    flags = [1 << (x+W*y) for x,y in deltas]
    lookup = {f:i for i,f in enumerate(flags)}
    universe = sum(flags)
    full = (1 << N)-1
    row = full // ((1 << W)-1)
    left = [row*((1 << (W-x))-1) for x in range(W)]
    def params(x,y):
        x %= W
        k = W*(y%n)
        return x, W-x, left[x], full^left[x], k, N-k
    shifts = [(params(x,y),params(-x,-y)) for x,y in deltas]
    def roll(b,p):
        x,u,l,r,k,v = p
        a = ((b & l) << x) | ((b & r) >> u)
        return (((a << k) & full) | (a >> v)) if k else a
    def added(b,i):
        p,q = shifts[i]
        return roll(b,p) | roll(b,q)

    # Symmetries are affine permutations commuting with p -> z-p.
    maps = [lambda x,y:(x+y,y), lambda x,y:(x,y+2*x-1),
            lambda x,y:(x+n//2,y), lambda x,y:(x,y+n//2)]
    units = {1}
    for u in range(2,n):
        if gcd(u,n) != 1 or u in units:
            continue
        v, powers = u, {1}
        while v not in powers:
            powers.add(v)
            v = v*u % n
        units = {a*b%n for a in units for b in powers}
        maps.extend([lambda x,y,u=u:(u*x+(1-u)//2,y),
                     lambda x,y,u=u:(x,u*y)])
    dt = np.uint8 if M <= 256 else np.uint16
    gens = []
    for f in maps:
        g = [pid[(a%n,b%n)] for a,b in (f(x,y) for x,y in reps)]
        assert len(set(g)) == M
        gens.append(np.array(g,dtype=dt))
    ident = np.arange(M,dtype=dt)
    perms, seen = [ident], {ident.tobytes()}
    for p in perms:
        for g in gens:
            pg = g[p]
            s = pg.tobytes()
            if s not in seen:
                seen.add(s)
                perms.append(pg)
    P = np.stack(perms)
    del seen, perms
    print("n",n,"unrestricted_pairs",M,"symmetry_group",len(P),flush=True)

    def inds(mask):
        while mask:
            f = mask & -mask
            yield lookup[f]
            mask ^= f

    survivors, stats = set(), []
    def record(mask):
        if mask in survivors:
            return
        I = list(inds(mask))
        assert len(I) == n
        orb = {sum(flags[i] for i in perm) for perm in P[:,I].tolist()}
        survivors.update(orb)
        core = {p for p in G if flags[pid[p]] & mask}
        assert len(core) == 2*n
        dp = np.zeros((n+1,n,n),dtype=object)
        dp[0,0,0] = 1
        for x,y in sorted(core):
            dp[1:] += np.roll(dp[:-1],(x,y),axis=(1,2))
        assert dp[n].sum() == comb(2*n,n) and dp[n,0,0] == 0
        assert dp[n-1].sum() == comb(2*n,n-1)
        counts = []
        for x,y in G:
            if (x,y) not in core:
                c = dp[n-1,-x%n,-y%n]
                if not c:
                    print("COUNTEREXAMPLE n",n,"A",sorted(core | {(x,y)}),
                          "size",2*n+1,"distinct_n_point_zero_sum_count",0,flush=True)
                    raise SystemExit
                counts.append(c)
        two_rows = False
        for a,b in G:
            if gcd(a,b,n) == 1:
                ys = {(a*x+b*y)%n for x,y in core}
                if len(ys) == 2 and gcd(max(ys)-min(ys),n) == 1:
                    two_rows = True
                    break
        stats.append((len(orb),two_rows,min(counts),max(counts)))

    nodes = 0
    # b is target (n,0) minus the signed support of the prefix. Its bit
    # at d_j excludes pair j. Both signs are accounted for by symmetry.
    def visit(b,avail,need,mask,stab):
        nonlocal nodes
        nodes += 1
        if nodes % 2048 == 0 and monotonic() > deadline:
            raise Budget
        if avail.bit_count() < need:
            return
        if need == 1:
            for i in inds(avail):
                record(mask | flags[i])
            return
        if stab is not None and len(stab) > 4:
            # Search one first choice in each orbit, retaining its orbit mates
            # below it. Only then exclude that whole orbit from later branches.
            pending, orbits = avail, []
            while pending:
                f = pending & -pending
                i = lookup[f]
                image = stab[:,i]
                ids = np.unique(image).tolist()
                om = sum(flags[j] for j in ids)
                assert pending & om == om
                pending ^= om
                orbits.append((len(ids),i,om))
            for _,i,om in sorted(orbits):
                if avail.bit_count() < need:
                    break
                f = flags[i]
                nb = b | added(b,i)
                nxt = (avail ^ f) & ~nb
                if nxt.bit_count() >= need-1:
                    visit(nb,nxt,need-1,mask | f,stab[stab[:,i] == i])
                avail ^= om
            return

        # Each color class consists of pairwise incompatible next choices:
        # if d_j is in b +/- d_i, choosing both already attains the target.
        # A completion needs a vertex outside the first need-1 such classes.
        rest = avail
        for c in range(need-1):
            if c + rest.bit_count() < need:
                return
            room = rest
            while room:
                f = room & -room
                rest ^= f
                room ^= f
                if room:
                    room &= added(b,lookup[f])
        while rest and avail.bit_count() >= need:
            f = rest & -rest
            rest ^= f
            avail ^= f
            nb = b | added(b,lookup[f])
            nxt = avail & ~nb
            if nxt.bit_count() >= need-1:
                visit(nb,nxt,need-1,mask | f,None)

    try:
        visit(1 << n,universe,n,0,P)
    except Budget:
        print("n",n,"PARTIAL","nodes",nodes,"certified_e0_free_cores_seen",
              len(survivors),"orbits_(size,two_rows,min_count,max_count)",stats,flush=True)
        return False
    print("n",n,"EXHAUSTIVE_over_all_n_pair_choices","nodes",nodes,
          "distinct_e0_free_cores",len(survivors),"outside_extensions",
          len(survivors)*(n*n-2*n),"uncovered",0,
          "orbits_(size,two_rows,min_count,max_count)",stats,flush=True)
    return True

end = monotonic()+265
for n in (6,12,18):
    if not search(n,end):
        break
```
