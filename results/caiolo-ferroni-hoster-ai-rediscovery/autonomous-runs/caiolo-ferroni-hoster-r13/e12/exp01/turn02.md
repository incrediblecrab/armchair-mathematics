```python
from pathlib import Path
import sys, time, pickle, random
work = Path("/tmp/rank3_dual_gb2507f3")
sys.path.insert(0,str(work))
from dual3 import *
src = r'''
from dual3 import *
from itertools import combinations
import random

def profile(sizes,lines):
    c = Counter()
    covered = set()
    for line in lines:
        edges = set(combinations(sorted(line),2))
        assert not covered.intersection(edges)
        covered.update(edges)
        b = sum(sizes[i] for i in line)
        for i in line:
            c[sizes[i],b] += 1
    for i,j in combinations(range(len(sizes)),2):
        if (i,j) not in covered:
            b = sizes[i]+sizes[j]
            c[sizes[i],b] += 1
            c[sizes[j],b] += 1
    return c

def samples(n,count=140):
    rng = random.Random(437119+n)
    for it in range(count):
        k = rng.randint(3,n)
        if it%5==0:
            s = [1]*k
            for _ in range(n-k):
                s[rng.randrange(min(3,k))] += 1
        else:
            cut = [0]+sorted(rng.sample(range(1,n),k-1))+[n]
            s = [b-a for a,b in zip(cut,cut[1:])]
        ids = sorted(range(k),key=lambda i:-s[i])
        if it%4:
            h = rng.randrange(2,k)
            if it%4==1:
                line = ids[:h]
            elif it%4==2:
                line = ids[-h:]
            else:
                line = [ids[0]]+list(rng.sample(ids[1:],h-1))
            lines = [tuple(sorted(line))]
            pivot = max(line,key=lambda i:s[i])
            outside = list(set(ids)-set(line))
            rng.shuffle(outside)
            while len(outside)>=2:
                q = rng.randint(2,len(outside))
                center = pivot if it%3 else rng.choice(line)
                lines.append(tuple(sorted([center]+outside[:q])))
                del outside[:q]
        else:
            lines = []
            used = set()
            for _ in range(k):
                if k<4: break
                line = tuple(sorted(rng.sample(ids,rng.randint(3,min(k-1,6)))))
                edges = set(combinations(line,2))
                if not edges.intersection(used):
                    used.update(edges)
                    lines.append(line)
        yield s,lines,profile(s,lines)

def concrete(W,c,index,D):
    v = sum(W[key][index]*m for key,m in c.items())
    packed,rem = divmod(v,D)
    assert rem==0
    return unpack(packed,(index+4)//2)

def padscale(n,a,b):
    return lcm(*range(1,n+1))**3//(a*(b-a)*(n-b))

def edgevals(n,W,r,t):
    # For an unordered pair of vertices of an independent basis triple, sum both orientations.
    S = lcm(*range(1,n+1))**3
    d = (r-1)//2
    v = {}
    for (a,b),rows in W.items():
        p = unpack(rows[r-5],d)
        if t=='lead': f=p[-1]
        elif t==0: f=p[0]
        else:
            num,den = t.numerator,t.denominator
            f=sum(x*(-num)**j*den**(d-j) for j,x in enumerate(p))
        div = a*(b-a)*(n-b)
        assert S%div==0
        v[a,b] = f*(S//div)
    return {(a,c,b):v[a,b]+v[c,b] for a in range(1,n-1)
            for c in range(a,n-a) for b in range(a+c,n)}
'''
(work/"search3.py").write_text(src)
from search3 import *
start=time.monotonic()
s=Sweep(40)
total=Counter()
tested=0
for n in range(8,41):
    D,W,H=s.weights(n)
    good,bad,examples={},{},{}
    for r in range(5,n-2):
        d=(r-1)//2
        sep,status=certify([unpack(row[r-5],d) for row in W.values()])
        total[status]+=1
        if sep is not None:
            good[r]=sep
        else:
            bad[r]=status
    choices=list(samples(n))
    for r in bad:
        ps=[concrete(W,c,r-5,D) for sizes,lines,c in choices]
        tested+=len(ps)
        ps.extend(unpack(row[r-5],(r-1)//2) for row in H.values())
        sep,status=certify(ps)
        examples[r]=sep
        if sep is None:
            print("sample separator inconclusive",n,r,status,flush=True)
            for (sizes,lines,c),p in zip(choices,ps):
                if certify([p])[0] is None:
                    print("investigate",n,r,sizes,lines,p,flush=True)
                    break
    with (work/f"n{n}.pkl").open("wb") as file:
        pickle.dump((D,W,good,bad,examples),file)
    print(n,"weights pass",len(good),"remaining",bad,
          "samples separated",sum(t is not None for t in examples.values()),
          "sec",round(time.monotonic()-start,1),flush=True)
print("totals",total,"explicit geometry/rank tests",tested)
```
