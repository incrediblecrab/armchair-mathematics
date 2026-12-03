```python
from itertools import combinations
from collections import Counter
from math import gcd
from time import monotonic
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

# For min positive weight 3, W=n/3. In dimensions 28..32,
# R=sqrt(n/3)<4 and R(R-3)<1. Any strict hit can use q<R:
# a descending bichromatic edge forces this, and monotone tables can use q=1.
# Hence all minimal positive sets are triples. If X contains exactly one
# positive triple E, then f(X)=1: extend E one bit at a time. At each
# accepting intermediate input, deleting any member of E gives 0, so its
# budget permits no sensitive upward bit. Thus any triple-independent S
# has at most 3 outside vertices i completing exactly one positive triple.
# Encode only this necessary condition, with orbit variables for triples.
def run(n, deadline):
    mask=(1<<n)-1
    def rots(x):
        for _ in range(n):
            yield x
            x=((x<<1)&mask)|(x>>(n-1))
    ids={}
    reps=[0]
    for tri in combinations(range(n),3):
        x=sum(1<<i for i in tri)
        if x not in ids:
            j=len(reps)
            reps.append(x)
            ids.update((y,j) for y in rots(x))
    targets=[]
    seen=set()
    for j,x in enumerate(reps[1:],1):
        if j in seen: continue
        targets.append(j)
        for u in range(1,n):
            if gcd(n,u)==1:
                seen.add(ids[sum(1<<((u*i)%n) for i in range(n) if (x>>i)&1)])
    bit=[1<<i for i in range(n)]
    trip={(i,j,k):ids[bit[i]|bit[j]|bit[k]] for i,j,k in combinations(range(n),3)}
    top=len(reps)-1
    encoded=set()
    def add(S,U):
        nonlocal top
        U=min(rots(U))
        if U in encoded: return False
        encoded.add(U)
        A=[i for i in range(n) if bit[i]&U]
        inside=sorted({trip[e] for e in combinations(A,3)})
        # g is forced true whenever S is independent.
        top+=1
        g=top
        S.add_clause([g]+inside)
        ps=[]
        for i in range(n):
            if U&bit[i]: continue
            cnt=Counter(trip[tuple(sorted((i,j,k)))] for j,k in combinations(A,2))
            uniq=[z for z,d in cnt.items() if d==1]
            if not uniq: continue
            top+=1
            ps.append(top)
            for z in uniq:
                S.add_clause([-g,top,-z]+[w for w in cnt if w!=z])
        if len(ps)>3:
            c=CardEnc.atmost(ps,bound=3,top_id=top,encoding=EncType.seqcounter)
            top=c.nv
            S.append_formula(c.clauses)
        return True

    def witnesses(model,limit):
        # Extend independent S in increasing order with 0 in S (by rotation).
        # 'one' and 'many' count distinct triples, not their rotation orbits.
        links=[[0]*n for _ in range(n)]
        for (i,j,k),z in trip.items():
            if model[z-1]>0:
                links[i][j]|=bit[k]
                links[i][k]|=bit[j]
                links[j][k]|=bit[i]
        found=set()
        def visit(A,U,one,many,last,cap):
            if len(found)>=limit or monotonic()>deadline: return
            if one.bit_count()>3:
                u=min(rots(U))
                if u not in encoded: found.add(u)
                return
            if len(A)==cap: return
            for v in range(last+1,n):
                if (one|many)&bit[v]: continue
                new,m=one,many
                for a in A:
                    w=links[a][v]
                    m|=new&w
                    new=(new|w)&~m
                visit(A+(v,),U|bit[v],new,m,v,cap)
                if len(found)>=limit: break
        for cap in [3,4,5,6,8]:
            visit((0,),1,0,0,0,cap)
            if found or monotonic()>deadline: break
        return found

    ruled=[]
    remaining=[]
    with Glucose4() as S:
        for i in range(1,n//2+1): add(S,1|bit[i])
        for target in targets:
            start=monotonic()
            state="budget"
            while monotonic()<min(deadline,start+10):
                S.conf_budget(1800)
                ans=S.solve_limited(assumptions=[target])
                if ans is False:
                    state="UNSAT"; break
                if ans is None: continue
                model=S.get_model()
                ws=witnesses(model,12)
                if not ws:
                    if monotonic()<deadline:
                        state="projection-compatible"
                    break
                for u in sorted(ws): add(S,u)
            if state=="UNSAT": ruled.append(hex(reps[target]))
            else: remaining.append((hex(reps[target]),state))
            if monotonic()>=deadline: break
    print("n",n,"excluded",ruled,"remaining",remaining,"untested",
          len(targets)-len(ruled)-len(remaining),"independent-set stars",len(encoded),flush=True)

end=monotonic()+274
for n in (29,31,28,30,32):
    if monotonic()>end: break
    run(n,min(end,monotonic()+62))
```
