```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

# Exhaust ALL gates with quarter-integral Walsh coefficients, in arbitrary
# dimension and after arbitrary invertible binary changes of coordinates.
# The earlier <=5-variable result handles the bottom of the reduction.
#
# Split each coefficient c/4 into |c| repeated signed characters. Parseval:
# sum c^2 = 16, so the resulting list has even length k <= 16. The vectors
# of negative terms at cube points form an affine binary code with all
# weights in {(k-4)/2,(k+4)/2}, hence constant mod 4. Taking mixed second
# differences of weight mod 4 gives 2*dot(u,v)=0 mod 4 for direction
# vectors u,v. Thus the code's direction space is self-orthogonal.
# With n nonzero singletons, select one copy of each: the column matrix
# is [I_n | A], so n <= k/2, and A A^T = I_n over F_2.
#
# Enumerate all such matrices modulo sorting A's columns and ordering its
# rows by weight. A zero singleton can be pinned after setting its cost to
# zero; this preserves quarter-integrality, and one pinning retains or
# improves the signed objective without increasing maximal support cost.

def frames(n,k):
    m = k-n
    allrows = range(1<<m)
    odd = [z for z in allrows if z.bit_count()%2]
    choices = sum(1<<z for z in odd)
    compat = {u:sum(1<<v for v in odd if v.bit_count() >= u.bit_count()
                    and (u&v).bit_count()%2 == 0) for u in odd}
    @lru_cache(None)
    def ordered(tie):
        # If columns i and i+1 have identical prefixes, the new bit in
        # column i must be >= the new bit in column i+1.
        return sum(1<<z for z in odd if not ((z>>1)&~z&tie))
    def go(rows,poss,tie):
        if len(rows)==n:
            yield tuple([1<<i for i in range(n)] +
                        [sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(m)])
            return
        cand = poss & ordered(tie)
        while cand:
            b = cand & -cand
            z = b.bit_length()-1
            cand ^= b
            yield from go(rows+(z,),poss & compat[z],tie & ~(z^(z>>1)))
    yield from go((),choices,(1<<(m-1))-1)

def passes_pair_parity(c):
    # For each nonzero difference mask, the unordered-pair products must
    # cancel in the autocorrelation; in particular their total is even.
    odd = [s for s,v in c.items() if v%2]
    p = 0
    for s,t in combinations(odd,2):
        p ^= 1<<(s^t)
    return p == 0

def certificate(c,n):
    a = [c[1<<i] for i in range(n)]
    ss = [s for s in c if not any(t!=s and s&t==s for t in c)]
    rows = [[(s>>i)&1 for i in range(n)] for s in ss]
    q = list(map(sum,zip(*rows)))
    N = len(rows)
    for it in range(257):
        e = sum(Fraction(x*x*N,16*y) for x,y in zip(a,q))
        if e<=1: return it,e
        grad = [(x/y)**2 for x,y in zip(a,q)]
        row = max(rows,key=lambda r:sum(b*g for b,g in zip(r,grad)))
        q = [u+b for u,b in zip(q,row)]
        N += 1
    return -1,e

def realizable(c,n):
    # Only needed for certificate failures. Flip inputs to make all
    # singleton coefficients positive, then try every other sign.
    singles = {1<<i for i in range(n)}
    other = sorted(c.keys()-singles)
    for choice in range(1<<len(other)):
        d = dict(c)
        for j,s in enumerate(other):
            if choice>>j&1: d[s] *= -1
        if all(sum(v*(-1)**((s&x).bit_count()) for s,v in d.items()) in (-4,4)
               for x in range(1<<n)):
            return d
    return None

for n in (8,7,6):
    for k in range(2*n,17,2):
        stats = Counter()
        worst = Fraction(0)
        failed = []
        for cols in frames(n,k):
            stats["frames"]+=1
            c = Counter(cols)
            if sum(v*v for v in c.values())!=16: continue
            stats["Parseval"]+=1
            if not passes_pair_parity(c): continue
            stats["pair-parity"]+=1
            it,e = certificate(c,n)
            if it >= 0:
                stats["certified"]+=1
                stats["max extra masks"]=max(it,stats["max extra masks"])
                worst=max(worst,e)
            elif (d:=realizable(c,n)) is not None:
                stats["unresolved realizable"]+=1
                if len(failed)<2: failed.append((d,e))
            else:
                stats["unrealizable hard"]+=1
        print(n,k,dict(stats),"largest certified energy",worst,
              "unresolved examples",failed,flush=True)
```
