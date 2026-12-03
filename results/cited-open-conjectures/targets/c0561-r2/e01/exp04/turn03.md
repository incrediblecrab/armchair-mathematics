```python
from math import comb
from fractions import Fraction
from functools import lru_cache
from collections import Counter

def minimal(masks):
    out = []
    for z in sorted(set(masks), key=lambda v: (v.bit_count(), v)):
        if not any(z & e == e for e in out):
            out.append(z)
    return tuple(out)

def check(m,b,d):
    n,c,q = 2*m+1,2*m+1-b,d+1
    bound = comb(n,d)
    letters = []
    root = 0
    for h in range(b+1):
        for j in (0,1):
            u = m+j-h
            bit = 1 << (2*h+j)
            letters.append((bit,h,u,comb(b,h)*comb(c,u)))
            if min(h,b-h) + min(u,c-u) <= d:
                root |= bit
    pairs = [(letters[i][0],letters[i][3],letters[i+1][3])
             for i in range(0,len(letters),2)]

    @lru_cache(None)
    def dp(a):
        non,low = (0,0),(-1,0)
        for bit,wl,wu in pairs:
            prev = max(non,low)
            newnon = max(prev,(non[0]+wu,non[1]|(bit<<1))) if a & (bit<<1) else prev
            low = (prev[0]+wl,prev[1]|bit) if a & bit else (-1,0)
            non = newnon
        return max(non,low)

    if dp(root)[0] <= bound:
        dp.cache_clear()
        return None

    # Sweep y at each fixed x. Between successive events exactly the
    # same letters can realize the trace, even when t exceeds 1000.
    def holes(s):
        t = q-s
        masks = set()
        for x in range(s+1):
            events = {0:0}
            for bit,h,u,_ in letters:
                if root & bit and x <= h <= x+b-s:
                    lo,hi = max(0,u-c+t),min(t,u)
                    if lo <= hi:
                        events[lo] = events.get(lo,0) ^ bit
                        if hi < t:
                            events[hi+1] = events.get(hi+1,0) ^ bit
            active = 0
            for y in sorted(events):
                active ^= events[y]
                masks.add(active)
        return minimal(masks)

    tests = [(s,holes(s)) for s in range(max(0,q-c),min(b,q)+1)]
    single = min((max(dp(root & ~z)[0] for z in masks),s)
                 for s,masks in tests)
    best,witness = max((w,bit) for bit,h,u,w in letters if root & bit)
    seen = set()
    def visit(a):
        nonlocal best,witness
        if a in seen:
            return
        seen.add(a)
        val,word = dp(a)
        if val <= best:
            return
        branches = None
        for s,masks in tests:
            if any(not (z & word) for z in masks):
                continue
            ch = [(dp(a & ~z)[0],a & ~z) for z in minimal(a & z for z in masks)]
            ch = sorted((v,A) for v,A in ch if v > best)
            if not ch:
                return
            score = ch[-1][0],len(ch)
            if branches is None or score < branches[0]:
                branches = score,ch
        if branches is None:
            best,witness = val,word
            return
        for v,A in reversed(branches[1]):
            if v > best:
                visit(A)
    visit(root)
    word = ''.join('.LU'[(witness>>(2*h)) & 3] for h in range(b+1))
    assert 'LU' not in word
    assert sum(w for bit,h,u,w in letters if witness & bit) == best
    assert all(any(not z & witness for z in masks) for s,masks in tests)
    dp.cache_clear()
    return best,bound,word,single,len(seen)

grid = list(range(5,201)) + [224,256,320,384,512,768,1024]
hard = nodes = single_closed = 0
nontrivial = Counter()
records = []
best_ratio = worst_single = None
for m in grid:
    row = []
    for b in range(1,min(23,m)+1):
        for gap in ((1,2) if m == 6 else (1,)):
            d = m-gap
            ans = check(m,b,d)
            if ans is None:
                continue
            best,den,word,(relaxed,s),v = ans
            hard += 1
            single_closed += relaxed <= den
            nodes += v
            if relaxed > den:
                nontrivial[(b,gap)] += 1
            fr = Fraction(best,den)
            row.append((fr,b,gap,word))
            r = fr,m,b,d,best,den,word
            if best_ratio is None or r[0] > best_ratio[0]:
                best_ratio = r
            r = Fraction(relaxed,den),m,b,d,s
            if worst_single is None or r[0] > worst_single[0]:
                worst_single = r
            if best > den:
                print("COUNTEREXAMPLE m,b,d,size,bound,word:",m,b,d,best,den,word,flush=True)
                for S in range(min(b,d+1)+1):
                    T = d+1-S
                    print(S,next((x,y) for x in range(S+1) for y in range(T+1)
                                 if not any(x<=h<=x+b-S and
                                            y<=m+int(z=='U')-h<=y+2*m+1-b-T
                                            for h,z in enumerate(word) if z!='.')))
                raise SystemExit
    peak = max(row)
    if peak[1] != 1 or peak[2] != 1:
        records.append((m,peak[1:]))
    if m in (5,6,16,32,64,128,200,256,512,1024):
        print("m",m,"hard count",len(row),"largest exact optimum/bound",peak[0],
              "at b,gap,word",peak[1:],flush=True)
assert hard == 2043
print("All 2043 previously unsettled slices exactly optimized. Search nodes:",nodes)
print("Closed by a single probe type:",single_closed,"of",hard,
      "other (b,gap):",sorted(nontrivial.items()))
print("Worst best-single-probe ratio,m,b,d,s:",worst_single)
print("Highest actual ratio,m,b,d,size,bound,word:",best_ratio)
print("m where b=1,gap=1 was not selected as best on hard slices:",records)
```
