```python
from pathlib import Path
import gzip, pickle, sys, time
from collections import Counter
from itertools import combinations
from functools import lru_cache

root = Path("/tmp/pieri_screen_jg9546fk")
sys.path.insert(0, str(root))
import screen as S

def catalog_grade(r, n):
    C = (1, 1) if r == 6 else (2,)
    shapes = lambda k: [v[::-1] for v in S.combinations_with_replacement(range(1, 9), k)]
    bysize = {}
    for b in shapes(r-3):
        bysize.setdefault(sum(b), []).append(b)
    pairs = [(a,b) for a in shapes(3) for b in bysize.get(n-sum(a), ())
             if b[0]+C[0] >= 3 and a[0]+C[0]+b[0]-b[-1] >= 3]
    counts = Counter()
    bytail = Counter()
    records = []
    if not pairs:
        return pairs, records, counts, bytail
    pad = lambda a,k: a+(0,)*(k-len(a))
    A,B = zip(*pairs)
    lam,nu = zip(*(S.pack(a,C,b) for a,b in pairs))
    inner = S.bound_tables(S.H[r], S.subsets_matrix([pad(a,r) for a in A]),
                           S.subsets_matrix([pad(b,r) for b in B]), n, False)
    outer = S.bound_tables(S.H[8], S.subsets_matrix(nu), S.subsets_matrix(lam), n, True)
    allbits = (1<<len(pairs))-1
    large = S.bits([max(v[0]-v[7],l[0]-l[7]) >= 6 for v,l in zip(nu,lam)])
    core4 = S.bits([min(v[0]-v[7],l[0]-l[7]) >= 4 for v,l in zip(nu,lam)])
    core7 = S.bits([max(v[0]-v[7],l[0]-l[7]) >= 7 for v,l in zip(nu,lam)])

    @lru_cache(None)
    def support(x):
        if any(x[r:]):
            return 0
        s = S.sums(x[:r])
        mask = allbits
        for k,tab in inner:
            mask &= tab[s[k]]
            if not mask: break
        return mask

    tails = ((0,0),(1,0),(1,1)) if r == 6 else ((0,),(1,),(2,))
    for tail in tails:
        for lead in S.bounded_parts(n+2-sum(tail), r, 16+C[0]):
            if lead[-1] < tail[0]: continue
            t = lead+tail
            spread = t[0]-t[7]
            if spread < 3: continue
            s = S.sums(t)
            ok = allbits if spread >= 6 else large
            for k,tab in outer:
                ok &= tab[s[k]]
                if not ok: break
            if not ok: continue
            corners = [i for i in range(8) if t[i] > (t[i+1] if i<7 else 0)]
            counts["eligible"] += ok.bit_count()
            core = (ok & core4 & (allbits if spread>=7 else core7)) if spread>=4 else 0
            if not any(tail) and len(corners)>=4:
                counts["turn1 eligible cross-check"] += core.bit_count()
            Z = list(combinations(corners,2))
            if r==6:
                Z += [(i-1,i) for i in corners if i and t[i-1]==t[i]]
            else:
                Z += [(i,i) for i in corners if t[i]-(t[i+1] if i<7 else 0)>=2]
            P = {}
            one=two=three=four=0
            for z in Z:
                p = ok & support(S.sub(t,z))
                if not p: continue
                P[z] = p
                four |= three & p
                three |= two & p
                two |= one & p
                one |= p
            exact = three & ~four
            if not exact: continue
            counts["three positive channels"] += exact.bit_count()
            bytail[(tail,len(corners))] += exact.bit_count()
            if not any(tail) and len(corners)>=4:
                counts["turn1 three-support cross-check"] += (core & exact).bit_count()
            P = {z:p&exact for z,p in P.items() if p&exact}
            assert sum(p.bit_count() for p in P.values())==3*exact.bit_count()
            records.append((t,exact,tuple(P.items()),core&exact))
            if r==6:
                hits=0
                for z,w in combinations(P,2):
                    if len({t[i] for i in z+w})==4:
                        hits |= P[z]&P[w]
                counts["domino disjoint pattern"] += hits.bit_count()
            elif len(corners)>=4:
                for i,j,k in combinations(corners,3):
                    tri = P.get((i,j),0)&P.get((i,k),0)&P.get((j,k),0)
                    if not tri: continue
                    counts["row triangle pattern"] += tri.bit_count()
                    for v in corners:
                        if v in (i,j,k): continue
                        x=S.sub(tuple(2*h for h in t),(i,j,k,v))
                        if any(x[r:]): continue
                        sx=S.sums(x[:r])
                        hit=tri
                        for K,tab in inner:
                            hit &= tab[(sx[K]+1)//2]
                            if not hit: break
                        counts["row positive fourth corner"] += hit.bit_count()
    support.cache_clear()
    return pairs, records, counts, bytail

start=time.monotonic()
totals={r:Counter() for r in (6,7)}
tails={r:Counter() for r in (6,7)}
for n in range(6,57):
    for r in (6,7):
        if n>8*r: continue
        pairs,records,c,t=catalog_grade(r,n)
        totals[r].update(c)
        tails[r].update(t)
        with gzip.open(root/f"grade_{r}_{n}.gz","wb",compresslevel=1) as f:
            pickle.dump((pairs,records),f,protocol=5)
    if n%10==0 or n==56 or time.monotonic()-start>240:
        print("through",n,"seconds",round(time.monotonic()-start,1),
              "domino",dict(totals[6]),"row",dict(totals[7]),flush=True)
    if time.monotonic()-start>240:
        break
print("three-support counts by (tail,number of corners)",tails,flush=True)
if n==56:
    assert totals[6]["turn1 eligible cross-check"]==2528556
    assert totals[7]["turn1 eligible cross-check"]==19698866
    assert totals[6]["turn1 three-support cross-check"]==0
    assert totals[7]["turn1 three-support cross-check"]==7156
```
