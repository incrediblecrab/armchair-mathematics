```python
from itertools import combinations
from functools import lru_cache
from sympy import ZZ
from sympy.polys.rings import ring

R,X,Y,E = ring("x,y,e",ZZ)

# Increasing (larger input, smaller input, operation) suffices: process
# leaves first, then append newly available gates in this key order.
def walk(tape, roots, lim, step, visit, lo=(0,0,0)):
    k=len(tape)
    if roots.bit_count()==1 and visit(k,tape[-1]):
        return True
    if k==lim:
        return False
    for j in range(lo[0],k):
        for i in range(lo[1] if j==lo[0] else 0,j+1):
            rr=(roots & ~((1<<i)|(1<<j))) | (1<<k)
            if rr.bit_count()>lim-k:
                continue
            for op in range(lo[2] if (j,i)==lo[:2] else 0,2):
                v=step(op,tape[i],tape[j])
                if v is None or v in tape:
                    continue
                tape.append(v)
                done=walk(tape,rr,lim,step,visit,(j,i,op))
                tape.pop()
                if done:
                    return True
    return False

def zzstep(op,a,b):
    return a*b if op else a+b

# All genuinely mixed verifier cases at m=6 not covered analytically:
# x,e and x,y,e. A third leaf with only one visible variable gives
# degree <=2 in x: at most one wire beyond a tree, hence at most
# two occurrences of x after unfolding. Horner needs at most 8 gates.
for nv in (1,2):
    vs=[X,E] if nv==1 else [X,Y,E]
    ver={}
    def record(k,q):
        key=tuple(sorted(q.items()))
        if key not in ver or ver[key][0]>k:
            ver[key]=(k,q)
    walk(vs,(1<<len(vs))-1,6,zzstep,record)
    print("visible",nv,"verifier templates",len(ver),flush=True)

    for p in (2,3):
        targets={}
        for k,q in ver.values():
            if any(sum(h)>6 and int(a)%p for h,a in q.items()):
                continue
            for z in range(6-nv):
                d={}
                for (i,j,h),a in q.items():
                    ij=(i,j)
                    d[ij]=(d.get(ij,0)+(2**z)*(1 if h else 2)*int(a))%p
                key=tuple(sorted((ij,b) for ij,b in d.items() if b))
                targets.setdefault(key,(k,str(q),z))

        missing=set(targets)
        costs={}
        for q in list(missing):
            if not q or all(ij==(0,0) for ij,b in q):
                costs[q]=1
                missing.remove(q)

        # Only needed as an upper-bound search: every hit is an exact
        # coefficient match. Limiting intermediate degrees may miss hits,
        # never produce spurious ones.
        @lru_cache(maxsize=60000)
        def step(op,a,b):
            d=dict(a) if not op else {}
            if op:
                for (i,j),u in a:
                    for (k,l),v in b:
                        h=(i+k,j+l)
                        d[h]=(d.get(h,0)+u*v)%p
            else:
                for h,v in b:
                    d[h]=(d.get(h,0)+v)%p
            if any(i+j>6 and v for (i,j),v in d.items()):
                return None
            return tuple(sorted((h,v) for h,v in d.items() if v))

        def hit(k,q):
            if q in missing:
                missing.remove(q)
                costs[q]=k
            return not missing

        for lim in range(1,9):
            if not missing:
                break
            for nvis in range(1,nv+1):
                for axes in combinations(((1,0),(0,1))[:nv],nvis):
                    for nc in range(min(p-1,(lim+1)//2-nvis),-1,-1):
                        for cs in combinations(range(1,p),nc):
                            tape=[((h,1),) for h in axes]+[(((0,0),b),) for b in cs]
                            if missing:
                                walk(tape,(1<<len(tape))-1,lim,step,hit)
        print("p",p,"targets",len(targets),"found costs",
              {k:list(costs.values()).count(k) for k in sorted(set(costs.values()))},
              "missing",len(missing),"examples",
              [(q,targets[q]) for q in sorted(missing)[:10]],flush=True)
        step.cache_clear()
```
