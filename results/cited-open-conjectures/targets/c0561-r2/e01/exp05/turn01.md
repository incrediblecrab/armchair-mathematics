```python
from functools import lru_cache
from itertools import combinations
from math import comb
import numpy as np

def search(m):
    n, R, end = 2*m+1, 2*m+1, m+1
    ranks = np.array(list(combinations(range(R), 5)), dtype=np.int16)
    weight = np.zeros((R, end), dtype=np.int64)
    for r in range(R):
        for p in range(max(0, r-m), r//2+1):
            e, s = m-r+p, r-2*p
            weight[r,p] = comb(m,p)*comb(m-p,e)*2**s
        assert sum(weight[r]) == comb(2*m,r)
    pref = np.pad(weight.cumsum(axis=1), ((0,0),(1,0)))
    bounds = np.array([comb(n,d) for d in range(4,m+1)], dtype=np.int64)

    @lru_cache(None)
    def table(k,h):
        # Probe: h whole pairs, u single coordinates, w untouched pairs.
        u, w = k-2*h, m-k+h
        traces = [(f,z,v) for f in range(h+1) for z in range(h-f+1)
                  for v in range(u+1)]
        words = (len(traces)+63)//64
        raw = np.zeros((R,end,words), dtype=np.uint64)
        r, p = np.ogrid[:R,:end]
        e, s = m-r+p, r-2*p
        for i,(f,z,v) in enumerate(traces):
            # f full, z empty, h-f-z mixed on whole pairs;
            # v ones on the u individually probed coordinates.
            ok = ((p >= f) & (e >= z) & (s >= h-f-z) &
                  (np.maximum(0,p-f-v) + np.maximum(0,e-z-(u-v)) <= w))
            raw[:,:,i//64] |= ok.astype(np.uint64) << (i%64)
        tab = np.zeros((end+1,end+1,R,words), dtype=np.uint64)
        for lo in range(end):
            for hi in range(lo+1,end+1):
                tab[lo,hi] = tab[lo,hi-1] | raw[:,hi-1]
        goal = np.array([(1 << min(64,len(traces)-64*j))-1
                         for j in range(words)], dtype=np.uint64)
        return tab, goal, traces

    def probe_types(k):
        hs = list(range(max(0,k-m), k//2+1))
        return list(dict.fromkeys([hs[0],hs[-1]]+hs))

    def covered(tab, rows, parts):
        j,lo,hi = parts[0]
        mask = tab[lo,hi,rows[:,j]].copy()
        for j,lo,hi in parts[1:]:
            mask |= tab[lo,hi,rows[:,j]]
        return mask

    total = size_ok = unmarked_ok = switches = 0
    first_survivor = None
    for a in range(end+1):
        for c in range(a,end+1):  # c=b+1; c=a also tests an empty middle.
            all_parts = [(0,c,end),(1,c,end),(2,a,c),(3,0,a),(4,0,a)]
            sizes = sum(pref[ranks[:,j],hi]-pref[ranks[:,j],lo]
                        for j,lo,hi in all_parts)
            # Largest d with strict size excess is the easiest VC test.
            ds = 3 + np.searchsorted(bounds,sizes,side="left")
            total += len(ranks)
            size_ok += np.count_nonzero(ds >= 4)
            for d in range(4,m+1):
                rows = ranks[ds == d]
                if not len(rows):
                    continue
                for h in probe_types(d+1):
                    tab, goal, _ = table(d+1,h)
                    rows = rows[~np.all(covered(tab,rows,all_parts)==goal,axis=1)]
                    if not len(rows):
                        break
                if not len(rows):
                    continue
                unmarked_ok += len(rows)
                if first_survivor is None:
                    rr = rows[0]
                    N = sum(int(pref[rr[j],hi]-pref[rr[j],lo])
                            for j,lo,hi in all_parts)
                    first_survivor = (d,tuple(map(int,rr)),a,c-1,N,comb(n,d))
                for t in range(a,c+1):
                    switches += len(rows)
                    zeros = [(1,c,end),(4,0,a),(2,a,t)]
                    ones  = [(0,c,end),(3,0,a),(2,t,c)]
                    live = rows
                    for h in probe_types(d):
                        tab, goal, _ = table(d,h)
                        shattered = (np.all(covered(tab,live,zeros)==goal,axis=1) &
                                     np.all(covered(tab,live,ones)==goal,axis=1))
                        live = live[~shattered]
                        if not len(live):
                            break
                    if len(live):
                        row = live[:1]
                        rr = row[0]
                        N = sum(int(pref[rr[j],hi]-pref[rr[j],lo])
                                for j,lo,hi in all_parts)
                        print("WIN m,n,d,ranks,a,b,t,size,bound:",
                              m,n,d,rr.tolist(),a,c-1,t,N,comb(n,d))
                        for marked,k in [(False,d+1),(True,d)]:
                            for h in probe_types(k):
                                tab,_,traces = table(k,h)
                                for bit,parts in ([(0,zeros),(1,ones)] if marked
                                                  else [(None,all_parts)]):
                                    mask = covered(tab,row,parts)[0]
                                    missing = next((tr for i,tr in enumerate(traces)
                                                    if not ((int(mask[i//64]) >>
                                                             (i%64)) & 1)), None)
                                    if missing is not None:
                                        print("missing (marked,h,bit,f,z,v):",
                                              marked,h,bit,*missing)
                                        break
                        return True
    print("m,total,size_ok,unmarked_ok,switches,wins:",
          m,total,size_ok,unmarked_ok,switches,0,
          "first unmarked survivor (d,ranks,a,b,size,bound):", first_survivor,
          flush=True)
    table.cache_clear()
    return False

for m in range(5,13):
    if search(m):
        break
```
