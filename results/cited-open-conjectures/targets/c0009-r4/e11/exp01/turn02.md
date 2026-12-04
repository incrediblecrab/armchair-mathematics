```python
from pathlib import Path
from tempfile import NamedTemporaryFile
from time import monotonic
from threading import Timer
from collections import Counter
from itertools import combinations
import numpy as np
from pysat.solvers import Solver

with np.load(Path("d27_gap_side_ec48jzym.npz")) as data:
    W, C, opts = (data[key] for key in ("W","C","opts"))

src = r'''
from itertools import combinations
from functools import lru_cache
from threading import Timer
from time import monotonic
from collections import defaultdict
from pysat.solvers import Solver

def experiment(w,c,mask,seconds):
    # Symbols 0,1,2 = levels; 3 = anchor; 4,5 = earlier/later-only.
    # Bit 3 marks the linear segment preceding z, i.e. the cyclic suffix.
    n=40
    core=list(w[c:])+[3]+list(w[:c])
    zi=27-c
    assert core[zi]==3
    slots=[[4+s for s in range(2) if mask>>(2*p+s)&1] for p in range(29)]
    def arcs(p,k):
        if p<28:
            yield int(core[p])+(8 if p<zi else 0),(p+1,k)
        if k<12:
            for a in slots[p]:
                yield a+(8 if p<=zi else 0),(p,k+1)
    # Trim the placement automaton to states on some complete placement.
    layers=[{(0,0)}]
    for i in range(n):
        layers.append({v for u in layers[-1] for _,v in arcs(*u)})
    layers[-1]&={(28,12)}
    for i in reversed(range(n)):
        layers[i]={u for u in layers[i] if any(v in layers[i+1] for _,v in arcs(*u))}
    if not layers[0]:
        return False,None,0,0
    clauses=[]
    nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    top=var()
    clauses.append([top])
    def add(*xs):
        if top not in xs:
            clauses.append([x for x in xs if x!=-top])
    def flags(keys):
        keys=list(keys)
        if len(keys)==1:
            return {keys[0]:top}
        vs={a:var() for a in keys}
        add(*vs.values())
        for a,b in combinations(vs.values(),2):
            add(-a,-b)
        return vs
    state=[flags(sorted(layer)) for layer in layers]
    labels=[]
    for i in range(n):
        moves={u:[(a,v) for a,v in arcs(*u) if v in layers[i+1]] for u in layers[i]}
        lab=flags(sorted({a for m in moves.values() for a,_ in m}))
        labels.append(lab)
        for u,ts in moves.items():
            f=state[i][u]
            add(-f,*(lab[a] for a,_ in ts))
            for a,v in ts:
                add(-f,-lab[a],state[i+1][v])
        for v in layers[i+1]:
            preds=[state[i][u] for u,ts in moves.items() if any(q==v for _,q in ts)]
            add(-state[i+1][v],*preds)

    def edge_status(a,b):
        # Called in natural linear order. Restore *anchor order* locally.
        if a==3 or b==3:
            return 1 if (b if a==3 else a)%8<3 else -1
        if a>=8 and b<8:
            a,b=b,a
        a,b=a%8,b%8
        if a<3 and b<3:
            return -1 if a>=b else 0
        if a<3 and b==5 or a==4 and b<3 or a==4 and b==5:
            return -1
        return 0
    E={}
    for i,j in combinations(range(n),2):
        ps=[(li,lj,edge_status(a,b)) for a,li in labels[i].items() for b,lj in labels[j].items()]
        ss={s for _,_,s in ps}
        e=top if ss=={1} else -top if ss=={-1} else var()
        E[i,j]=e
        if abs(e)!=top:
            for li,lj,s in ps:
                if s:
                    add(-li,-lj,s*e)

    # Every vertex not in a nine-clique must have a blue neighbor in it.
    for i in range(n):
        for h in range(3):
            clause=[v for a,v in labels[i].items() if a%8==h]
            for j in range(n):
                if i==j:
                    continue
                e=E[min(i,j),max(i,j)]
                if e==-top:
                    continue
                for a,t in labels[j].items():
                    if a%8!=h:
                        continue
                    if t==top or e==top:
                        clause.append(e if t==top else t)
                    else:
                        v=var()
                        add(-v,t)
                        add(-v,e)
                        clause.append(v)
            add(*clause)

    # L/H(v-count,i,j): starts at the low/high end of [i,j] and
    # alternates inward. Only implications towards longer paths are needed.
    L,H={},{}
    for width in range(1,n):
        for i in range(n-width):
            j=i+width
            e=E[i,j]
            for t in range(2,min(10,width+1)+1):
                l=h=-top
                if t<10:
                    l,h=var(),var()
                    L[t,i,j],H[t,i,j]=l,h
                if width>=t:
                    add(-L[t,i,j-1],l)
                    add(-H[t,i+1,j],h)
                add(e,-(top if t==2 else H[t-1,i+1,j]),l)
                add(e,-(top if t==2 else L[t-1,i,j-1]),h)

    # A monotone C5 is exactly a four-edge increasing blue path with
    # a blue edge joining its extreme vertices.
    D={1:E}
    for t in (2,3,4):
        T={}
        for i in range(n-t):
            for j in range(i+t,n):
                pairs=[(D[t-1].get((i,k),-top),E[k,j]) for k in range(i+t-1,j)]
                pairs=[(a,b) for a,b in pairs if a!=-top and b!=-top]
                v=-E[i,j] if t==4 else (var() if pairs else -top)
                T[i,j]=v
                for a,b in pairs:
                    add(-a,-b,v)
        D[t]=T

    def counts(blue):
        # Independent subset-count recurrence, not SAT reachability flags.
        def paths(refl):
            @lru_cache(None)
            def walk(i,j,t,d):
                if blue[i][j]:
                    return 0
                if t==2:
                    return 1
                if d==0:
                    return sum(walk(k,j,t-1,1) for k in range(i+1,j))
                return sum(walk(i,k,t-1,0) for k in range(i+1,j))
            return sum(walk(i,j,10,refl) for i in range(n) for j in range(i+9,n))
        cyc=sum(blue[a][b] and blue[b][d] and blue[d][e] and blue[e][f] and blue[a][f]
                for a,b,d,e,f in combinations(range(n),5))
        return paths(0),paths(1),cyc

    with Solver(name='g4',bootstrap_with=clauses) as S:
        timeout=Timer(seconds,S.interrupt)
        timeout.daemon=True
        timeout.start()
        try:
            ans=S.solve_limited(expect_interrupt=True)
        finally:
            timeout.cancel()
            timeout.join()
        conf=S.accum_stats()['conflicts']
        if ans:
            model=set(S.get_model())
            blue=[[False]*n for _ in range(n)]
            for (i,j),v in E.items():
                blue[i][j]=blue[j][i]=v in model
            ct=counts(blue)
            assert ct==(0,0,0),ct
            return True,([sum((1<<j) for j in range(n) if row[j]) for row in blue],ct),conf,len(clauses)
        return ans,None,conf,len(clauses)
'''
with NamedTemporaryFile(mode="w",prefix="d27_joint_",suffix=".py",dir=".",delete=False) as f:
    f.write(src)
    module_path=f.name
exec(compile(src,module_path,"exec"))

def word(i):
    return ''.join(map(str,W[i]))
def options(i):
    return [(t//2,"EL"[t%2]) for t in range(58) if int(opts[i])>>t&1]
print("module:",module_path)
print("first examples:",[(word(i),int(C[i]),options(i)) for i in (0,401,12500)],flush=True)

# Start with the narrowest placement domains, excluding the already
# exhausted three-block word. Do not fix the anchor's absolute position.
todo=sorted((i for i in range(len(C)) if word(i)!='0'*9+'1'*9+'2'*9),
            key=lambda i:(int(opts[i]).bit_count(),word(i),int(C[i])))
start=monotonic()
tot=Counter()
records=[]
for i in todo[:100]:
    if monotonic()-start>242:
        break
    ans,witness,conf,ncl=experiment(W[i],int(C[i]),int(opts[i]),4.0)
    status={False:"exhausted",None:"timeout",True:"witness"}[ans]
    tot[status]+=1
    records.append((i,word(i),int(C[i]),status,conf))
    if len(records)<=5 or ans is True or len(records)%20==0:
        print("branch",records[-1],"clauses",ncl,"tallies",dict(tot),flush=True)
    if ans:
        print("blue neighbor masks in natural order; (I,R,C):",witness,flush=True)
        break
with NamedTemporaryFile(mode="w",prefix="d27_joint_log_",suffix=".tsv",dir=".",delete=False) as f:
    for r in records:
        print(*r,sep="\t",file=f)
    log=f.name
print("joint totals:",dict(tot),"log:",log,"elapsed",round(monotonic()-start,1),flush=True)
```
