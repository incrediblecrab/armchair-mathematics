```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations
from functools import lru_cache
from balance_factor_probe import Test
from time import monotonic

@lru_cache(None)
def derangements(m):
    return [p for p in permutations(range(m)) if all(i!=j for i,j in enumerate(p))]

def add_exchanges(t, m, shorter=True):
    # Cut the m outgoing factor arcs at tails V. If the replacement sends
    # tail i to succ(V[p[i]]), it traverses the old segment after V[p[i]].
    # Following these weighted segments gives the exact new cycle lengths.
    at={x:(h,i) for h,C in enumerate(t.cs) for i,x in enumerate(C)}
    count=0
    for V in combinations(range(t.n),m):
        which=[at[v][0] for v in V]
        used=sorted(set(which))
        if len(used)<2: continue
        r=[0]*m
        length=[0]*m
        for h in used:
            ids=[i for i in range(m) if which[i]==h]
            for i,j in zip(ids,ids[1:]+ids[:1]):
                r[i]=j
                length[i]=(V[j]-V[i])%t.lens[h] or t.lens[h]
        original=sorted(t.lens[h] for h in used)
        ends=[t.nxt[v] for v in V]
        for p in derangements(m):
            if any(V[i]==ends[j] or t.nxt[ends[j]]==V[i] for i,j in enumerate(p)):
                continue
            seen=0
            lens=[]
            for i in range(m):
                if (seen>>i)&1: continue
                total=0
                while not (seen>>i)&1:
                    seen |= 1<<i
                    j=p[i]
                    total+=length[j]
                    i=r[j]
                lens.append(total)
            if len(lens)<len(original) or (shorter and len(lens)==len(original) and sorted(lens)<original):
                t.add([-t.arc[v][ends[j]] for v,j in zip(V,p)])
                count+=1
    return count

if __name__=="__main__":
    for p,q in ((3,3),(3,4),(3,12),(4,7),(6,9),(3,27),(10,10),(10,30),(20,20)):
        now=monotonic()
        t=Test([p,q])
        num=add_exchanges(t,4)
        print((p,q),"four-cut improving clauses",num,"build seconds",round(monotonic()-now,2),flush=True)
        A,B=t.cs
        F=t.witness(A,B)
        R=t.witness(B,A)
        mode=t.pool.id()
        t.add([-mode,F[0]])
        t.add([-mode]+R)
        for z in F+R: t.add([mode,-z])
        for lit in (mode,-mode):
            t.s.conf_budget(18000)
            res=t.s.solve_limited(assumptions=[lit])
            print("  ","both bad" if lit>0 else "neutral",res,t.s.accum_stats(),flush=True)
        t.s.delete()
'''
Path("balance_exchanges.py").write_text(src)
exec(compile(src,"balance_exchanges.py","exec"))
```
