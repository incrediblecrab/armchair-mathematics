```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Can a hole consist entirely of distinct designated private representatives?
# Test the induced graph on D and its representatives, not just D and the hole.
# An UNSAT here excludes all extensions, including arbitrary other outside edges.
def canon(s):
    return min(t[i:]+t[:i] for t in (s,s[::-1]) for i in range(len(s)))

def trial(p,q,s,cap,seconds=1.5):
    d=p+q
    n=2*d
    A=(1<<p)-1
    B=((1<<d)-1)^A
    labels=[iter(range(p)),iter(range(p,d))]
    H=[d+next(labels[t]) for t in s]
    hs=set(H)
    cycle={tuple(sorted((H[i-1],H[i]))) for i in range(len(H))}
    V={}; fixed=[0]*n; unk=[[] for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j<d:
            f=True if i<p<=j else None
        elif i<d:
            f=(j==d+i)
        elif i in hs and j in hs:
            f=(i,j) in cycle
        else:
            f=None
        if f is True:
            fixed[i]|=1<<j; fixed[j]|=1<<i
        if f is None:
            v=len(V)+1; V[i,j]=v
            unk[i].append(v); unk[j].append(v)
    # A missing opposite anchor before c and three consecutive H-vertices
    # force c adjacent to every same-side anchor absent from those vertices.
    mandatory=set()
    for direction,i in product((-1,1),range(len(H))):
        x,y,z=[H[(i+direction*k)%len(H)]-d for k in range(3)]
        same,opp=(A,B) if x<p else (B,A)
        used=(1<<x)|(1<<y)|(1<<z)
        if opp & ~used:
            for a in range(d):
                if (same & ~used)>>a&1:
                    mandatory.add(tuple(sorted((a,x))))
    ff=fixed.copy()
    for i,j in mandatory:
        ff[i]|=1<<j; ff[j]|=1<<i
    if max(z.bit_count() for z in ff)>cap:
        return 'degree'
    top=len(V); clauses=[[V[e]] for e in mandatory]
    for i in range(n):
        k=cap-fixed[i].bit_count()
        if k<0: return 'degree'
        if k<len(unk[i]):
            c=CardEnc.atmost(unk[i],bound=k,top_id=top,encoding=EncType.seqcounter)
            top=c.nv; clauses.extend(c.clauses)
    start=monotonic()
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        while monotonic()-start<seconds:
            sol.conf_budget(3000)
            ok=sol.solve_limited()
            if ok is None: continue
            if not ok: return 'UNSAT'
            model=sol.get_model()
            adj=fixed.copy()
            for (i,j),v in V.items():
                if model[v-1]>0: adj[i]|=1<<j; adj[j]|=1<<i
            added=0
            def walk(path,can):
                nonlocal added
                if len(path)==6:
                    if path[0]>path[-1]: return
                    cut=[]
                    for b in range(1,6):
                        for a in range(b):
                            u,v=sorted((path[a],path[b]))
                            lit=V.get((u,v))
                            if lit: cut.append(-lit if b==a+1 else lit)
                    sol.add_clause(cut)
                    added+=1
                    return
                last=path[-1]; moves=can & adj[last]
                remain=can & ~adj[last]
                while moves and added<160:
                    t=moves&-moves; moves-=t
                    walk(path+[t.bit_length()-1],remain)
            for i in range(n):
                walk([i],((1<<n)-1)^(1<<i))
                if added>=160: break
            if not added: return 'SAT'
    return 'budget'

start=monotonic()
for d in (12,11,10,9,8,7,6,5):
    for p in range(2,d//2+1):
        q=d-p
        if q+1>9: continue
        result={cap:Counter() for cap in (7,8,9) if q+1<=cap}
        for L in (4,5,6):
            for s in product((0,1),repeat=L):
                # Some cross-pair has to miss H completely.
                if s!=canon(s) or s.count(0)>=p or s.count(1)>=q: continue
                prev=None
                for cap in sorted(result,reverse=True):
                    if prev in ('degree','UNSAT'): ans=prev
                    elif monotonic()-start>265: ans='not run'
                    else: ans=trial(p,q,s,cap)
                    result[cap][L,ans]+=1
                    prev=ans
        print((p,q),{k:dict(v) for k,v in result.items()},flush=True)
```
