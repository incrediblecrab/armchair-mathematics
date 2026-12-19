```python
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path
import tempfile, json

work = Path(tempfile.mkdtemp(prefix="ray31-", dir="."))
print("work:", work, flush=True)

@cache
def parts(n, hi):
    if n == 0:
        return ((),)
    return tuple((v,) + tail for v in range(min(n, hi), 0, -1)
                 for tail in parts(n-v, v))

def regenerate(p):
    stats = Counter()
    saved = []
    for m in range(3, (p-1)//3 + 1):
        for q in range(3, (p-1)//m + 1):
            total = p-m
            def lo(r):
                return max(m+r[0]-1, (m+sum(r)+2)//2)
            def upper(r):
                return p-1-m-sum(r)
            def pops(rem, num, low):
                if num == 1:
                    if rem >= low:
                        yield (rem,)
                    return
                for a in range(low, rem//num + 1):
                    for z in pops(rem-a, num-1, a):
                        yield (a,) + z
            for aa in pops(total, q, 1):
                groups = sorted(Counter(aa).items())
                from math import prod, comb
                stats["raw"] += prod(comb(len(parts(a,m))+j-1,j) for a,j in groups)
                options = [tuple(r for r in parts(a,m) if lo(r)<=upper(r)) for a in aa]
                if not all(options):
                    continue
                suffix = [0]*(q+1)
                for i in reversed(range(q)):
                    suffix[i] = suffix[i+1]+min(map(lo,options[i]))
                def visit(i, start, used, rr, ll):
                    if used+suffix[i]>p:
                        return
                    if i<q:
                        for index in range(start,len(options[i])):
                            r = options[i][index]
                            l = lo(r)
                            if used+l+suffix[i+1] <= p:
                                visit(i+1, index if i+1<q and aa[i]==aa[i+1] else 0,
                                      used+l, rr+(r,), ll+(l,))
                        return
                    stats["base"] += 1
                    out = []
                    def merge(bounds):
                        if len(out)<len(bounds):
                            out.extend([0]*(len(bounds)-len(out)))
                        for h,v in enumerate(bounds):
                            out[h] = max(out[h],v)
                    for j,r in enumerate(rr):
                        b = max(s[0] for h,s in enumerate(rr) if h!=j)
                        merge([b+w-1 for w in r[q-2:]])
                    if used+sum(out)>p:
                        return
                    stats["star"] += 1
                    for t in range(1,m+1):
                        if sum(r[0]>=t for r in rr)<2:
                            break
                        n = 1+sum(sum(w>=t for w in r) for r in rr)
                        merge([2*t-1]*max(0,(n+4)//2-q))
                    slack = p-used-sum(out)
                    if slack<0:
                        return
                    stats["profiles"] += 1
                    stats["q3-without-out"] += int(q==3 and not out)
                    records = []
                    def allot(j, left, caps):
                        if j==q:
                            records.append(caps)
                            stats["all-indexed"] += 1
                            stats["full-indexed"] += int(left==0)
                            canonical = all(rr[h]!=rr[h-1] or caps[h]>=caps[h-1]
                                            for h in range(1,q))
                            stats["all-unordered"] += canonical
                            stats["full-unordered"] += canonical and left==0
                            return
                        for inc in range(1+min(left,upper(rr[j])-ll[j])):
                            allot(j+1,left-inc,caps+(ll[j]+inc,))
                    allot(0,slack,())
                    saved.append(dict(m=m,r=rr,l=ll,out=out,slack=slack,c=records))
                visit(0,0,1,(),())
    f = work / f"p{p}.json"
    f.write_text(json.dumps(saved,separators=(",",":")))
    print(p,dict(stats), "profiles by (m,q,slack):",
          sorted(Counter((s["m"],len(s["r"]),s["slack"]) for s in saved).items()),
          flush=True)
    if p==23:
        print(saved, flush=True)
for p in (23,29,31):
    regenerate(p)
```
