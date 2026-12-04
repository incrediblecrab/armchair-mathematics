```python
from itertools import product, combinations, permutations
from functools import lru_cache
from collections import Counter
import ctypes.util, shutil

print("Native:", {x:ctypes.util.find_library(x) for x in ("z3","cvc5","gmp","glpk")},
      {x:shutil.which(x) for x in ("z3","cvc5","g++","minisat","cbc")}, flush=True)

I=tuple(range(12))
def sw(p,k):
    return p[:k]+(p[k+1],p[k])+p[k+2:]

@lru_cache(None)
def words(n):
    ans=[]
    for r in range(1,n//2+1):
        for gaps in product((1,2),repeat=r-1):
            c=[0]
            for g in gaps: c.append(c[-1]+g)
            for w in product(c,repeat=n):
                if any(w.count(k)<2 for k in c): continue
                path=[I]
                for k in w: path.append(sw(path[-1],k))
                if path[-1]!=I: continue
                uniq=list(dict.fromkeys(path))
                idx=tuple(uniq.index(p) for p in path)
                near=tuple(sum(1<<j for j,z in enumerate(uniq)
                               if z==p or any(sw(p,k)==z for k in c)) for p in uniq)
                ans.append((w,idx,near))
    return ans

def schedules(n):
    out=set()
    for pos in combinations(range(10),n):
        s=tuple(int(t not in pos) for t in range(10))
        out.add(min(s[k:]+s[:k] for k in range(10)))
    return sorted(out)

def runfilter(s,i):
    q=0;runs=[]
    for t,b in enumerate(s):
        if b!=i: continue
        if t==0 or s[t-1]!=i: runs.append([])
        runs[-1].append(q);q+=1
    tests=[(j,h) for run in runs for j in run for h in range(j+2,run[-1]+2)]
    return [(w,p,d) for w,p,d in words(q)
            if not any(d[p[j]]>>p[h]&1 for j,h in tests)]

# Variables in this relaxation are utilities of the ten visited report pairs,
# separately for each mover. Comparisons are only between unilateral alternatives
# against the same opponent report. A strict edge within an SCC is impossible.
def possible(s,ps,ds):
    for i in (0,1):
        p,o=ps[i],ps[1-i]
        reach=[1<<u for u in range(10)]
        strict=[]
        for t in range(10):
            if s[t]!=i: continue
            winner=(t+1)%10
            strict.append((t,winner))
            for u in range(10):
                if o[u]==o[t] and ds[i][p[t]]>>p[u]&1:
                    reach[u]|=1<<winner
        for k in range(10):
            for j in range(10):
                if reach[j]>>k&1: reach[j]|=reach[k]
        if any(reach[v]>>u&1 for u,v in strict): return False
    return True

for n in (2,4):
    total=Counter()
    for s in schedules(n):
        pos=[tuple(s[:t].count(i) for t in range(10)) for i in (0,1)]
        aa,bb=runfilter(s,0),runfilter(s,1)
        ct=Counter()
        for a,p,d in aa:
            pp=tuple(p[k] for k in pos[0])
            for b,q,e in bb:
                qq=tuple(q[k] for k in pos[1])
                if len(set(zip(pp,qq)))!=10: continue
                ct["simple"]+=1
                if possible(s,(pp,qq),(d,e)):
                    ct["pass"]+=1
        if ct:
            print("schedule",''.join(map(str,s)),ct["simple"],ct["pass"])
        total.update(ct)
    print("SPLIT",n,10-n,"simple",total["simple"],"pass",total["pass"],flush=True)

# Check the compact ownership encoding against RR, including *all* incorrect
# ownership guesses, before using it with an unknown second initial report.
# For item x let a,b be the counts of agent-1-owned / agent-2-owned items
# strictly above x in their respective reports. If 1 owns x, its pick must
# precede 2's next own pick after that prefix: 2a < 2b+1. If 2 owns x,
# analogously 2b+1 < 2a. Turns here are zero-based.
def rr(p,q):
    used=set(); take=[]
    for t in range(len(p)):
        x=next(x for x in (p,q)[t%2] if x not in used)
        used.add(x);take.append(x)
    return take

m=6;p=tuple(range(m))
checks=solutions=residuals=changed=0
for q in permutations(p):
    seq=rr(p,q); truth=set(seq[::2])
    for h in combinations(p,m//2):
        own=set(h)
        a={x:len(own.intersection(p[:j])) for j,x in enumerate(p)}
        b={x:len(set(q[:j])-own) for j,x in enumerate(q)}
        sat=all((x in own)==(a[x]<=b[x]) for x in p)
        assert sat==(own==truth)
        checks+=1;solutions+=sat
    for i,(r,o) in enumerate(((p,q),(q,p))):
        for k in range(m-1):
            alt=sw(r,k)
            new=rr(alt,o) if i==0 else rr(o,alt)
            residuals+=1
            if set(new[::2])==truth: continue
            changed+=1
            t=next(j for j in range(m) if seq[j]!=new[j])
            a,b=r[k:k+2]
            before=set(r[:k])|set(o[:min(o.index(a),o.index(b))])
            assert before==set(seq[:t]) and t%2==i
print("Ownership guesses / satisfying:",checks,solutions)
print("Residual checks / allocation-changing:",residuals,changed)
```
