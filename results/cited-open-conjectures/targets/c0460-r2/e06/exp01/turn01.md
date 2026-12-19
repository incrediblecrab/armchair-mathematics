```python
from pathlib import Path
from tempfile import mkdtemp
from math import isqrt
from collections import Counter
import json

work = Path(mkdtemp(prefix="randic_star_"))
source = r'''
from math import isqrt
from collections import defaultdict

def mixed(k):
    """Yield (sorted endpoint profile, numerator, denominator) for S-H upper bounds > 0."""
    K, T = 2*k-2, 1000
    scale = 6*K
    top = K+3
    u = [0] + [isqrt(T*T//d) for d in range(1,top+1)]
    y = [max(0,u[2]-x-1) for x in u]
    p = {3:13}
    for d in range(4,top+1):
        p[d] = min(2*y[3]*y[d]//T-13,(2*y[4]*y[d]-y[4]**2)//T)
    assert all(T*(p[i]+p[j]) <= 2*y[i]*y[j]
               for i in p for j in range(i,top+1))
    by_d = defaultdict(list)
    zeros = []
    for c in range(2,K+3):
        for b in (0,1):
            if (c,b)==(2,0): continue
            d, s = c+b, c-2
            B = (c*(u[2]+1-u[d])**2+b*(T-u[d])**2+T-1)//T
            for a in range(c+1):
                sw = scale*a//(a+1) if a<3 else scale+6*(a-3)*s
                v = scale*(B-a*p[d]+260*a-520*b)-520*sw
                row = (s,v,(c,b,a))
                if s: by_d[d].append(row)
                else: zeros.append(row)
    assert max(v for _,v,_ in zeros)<0
    options = []
    best = [None]*(K+1)
    for D in range(3,top+1):
        for s,v,t in by_d[D]:
            options.append((s,v,t))
            if best[s] is None or v>best[s]: best[s]=v
        target = scale*(480*D+520*k)
        if not any(x is not None and K*x>target*s for s,x in enumerate(best)):
            continue
        singles = [(s,v) for s,v in enumerate(best) if v is not None]
        dp = [0]
        for j in range(1,K+1):
            dp.append(max(v+dp[j-s] for s,v in singles if s<=j))
        if dp[K]<=target: continue
        viable = sorted((s,v,t) for s,v,t in options if v+dp[K-s]>target)
        path = []
        def finish(j,score,parity):
            if j==len(zeros):
                if not parity:
                    yield tuple(sorted(path)),score-target,scale*T
                return
            _,v,t = zeros[j]
            n = (score-target-1)//(-v)
            for i in range(n+1):
                yield from finish(j+1,score+i*v,parity^((i*t[2])&1))
                if i<n: path.append(t)
            if n: del path[-n:]
        def rec(start,left,score,parity,hit):
            if not left:
                if hit: yield from finish(0,score,parity)
                return
            for j in range(start,len(viable)):
                s,v,t=viable[j]
                if s>left: break
                if score+v+dp[left-s]<=target: continue
                path.append(t)
                yield from rec(j,left-s,score+v,parity^(t[2]&1),hit or t[0]+t[1]==D)
                path.pop()
        yield from rec(0,K,0,0,False)
'''
(work/"screen.py").write_text(source)
exec(source)
import networkx as nx
from fractions import Fraction
print("WORK", work, flush=True)
for k in (55,56,57):
    count = feasible = 0
    by_size = Counter()
    best = None
    with (work/f"k{k}.jsonl").open("w") as out:
        for P,num,den in mixed(k):
            count += 1
            if not nx.is_graphical([a for c,b,a in P],method="eg"): continue
            feasible += 1
            by_size[(len(P),max(a for c,b,a in P))] += 1
            out.write(json.dumps([P,num,den])+"\n")
            if best is None or num>best[0]: best=(num,den,P)
    print("rank",k,"positive_even",count,"graphical",feasible,
          "(h,g) counts",sorted(by_size.items()),flush=True)
    if best:
        print("highest graphical mixed bound",Fraction(best[0],best[1]),
              "profile",sorted(Counter(best[2]).items()),flush=True)
```
