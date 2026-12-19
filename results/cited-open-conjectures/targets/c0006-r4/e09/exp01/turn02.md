```python
from pathlib import Path
import tempfile, time, itertools, math
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

work = Path("/home/runner/work/_temp/w/mc6-ap6-profiles-z37douzv")
table = work / "profiles.txt"
assert table.is_file()
module = work / "search28.py"
source = r'''
from itertools import combinations
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def build(h, *, anchor=True, cycles=True):
    # h is the zero-based original position of the first full vertex.
    n=28
    tab=Path(__file__).with_name("profiles.txt")
    prof=[(int(w,16),int(t,16)) for w,t,_ in (l.split() for l in tab.read_text().splitlines())]
    p=IDPool()
    fresh=p.id
    F=[]
    def card(xs,k,lower=False):
        if lower:
            xs=[-x for x in xs]; k=len(xs)-k
        if k>=len(xs):return
        if k==0:
            F.extend([[-x] for x in xs]);return
        F.extend(CardEnc.atmost(xs,k,vpool=p,encoding=EncType.seqcounter).clauses)
    def disj(xs):
        if len(xs)==1:return xs[0]
        z=fresh(); F.append([-z,*xs]); F.extend([[-a,z] for a in xs]);return z
    E={}
    for i,j in combinations(range(n),2):E[i,j]=E[j,i]=fresh()
    # Positive edge literal = blue.
    slack=[]
    for i in range(n):
        inc=[E[i,j] for j in range(n) if i!=j]
        card(inc,7+(i<h),True)
        if i==h:
            card(inc,7)
        else:
            d=[fresh() for _ in range(8)]
            slack.extend(d)
            F.extend([[-b,a] for a,b in zip(d,d[1:])])
            if i<h:F.append([d[0]])
            # blue-degree + (8-deficit) <= 15
            card(inc+[-x for x in d],15)
    card(slack,8)

    # Alternating traversals: Q is the final blue edge of an r-edge
    # left-first traversal. For each terminal vertex scan farther edges first.
    Q={(i,j):E[i,j] for i,j in combinations(range(n),2)}
    for r in range(1,5):
        nxt={}
        for u in range(n):
            line=([(i,u) for i in range(u)] if r%2 else
                  [(u,j) for j in reversed(range(u+1,n))])
            seen=None
            for key in line:
                if seen is not None:
                    if r==4:F.append([-seen,-E[key]])
                    else:
                        z=fresh();nxt[key]=z;F.append([-seen,-E[key],z])
                if key in Q:
                    if seen is None:seen=Q[key]
                    else:
                        z=fresh()
                        F.extend([[-seen,z],[-Q[key],z]])
                        seen=z
        Q=nxt

    if cycles:
        # Exact-length increasing red paths of 2, 3, 4 edges from i to j.
        Q={(i,j):-E[i,j] for i,j in combinations(range(n),2)}
        for r in range(2,5):
            nxt={}
            for i in range(n):
                for j in range(i+r,n-1):
                    z=fresh();nxt[i,j]=z
                    F.extend([[-Q[i,a],E[a,j],z] for a in range(i+r-1,j)])
            Q=nxt
        for (i,j),z in Q.items():
            for e in range(j+1,n):F.append([-z,E[j,e],E[i,e]])

    if anchor:
        # Choose one observed word. In this fixed cyclic order, count the
        # blue neighbours skipped, to map each red neighbour to its word index.
        seq=list(range(h+1,n))+list(range(h))
        choices=[(w,t,fresh()) for w,t in prof if t & ((1<<(h+1))-1)]
        F.append([z for w,t,z in choices])
        W=[[fresh() for _ in range(4)] for j in range(20)]
        for w,t,z in choices:
            for j in range(20):F.append([-z,W[j][(w>>(2*j))&3]])
        for row in W:card(row,1)
        S=[]
        for i in range(28):
            row={b:fresh() for b in range(max(0,i-20),min(7,i)+1)}
            F.append(list(row.values()));card(list(row.values()),1)
            S.append(row)
        for i,j in enumerate(seq):
            e=E[h,j]
            for b,z in S[i].items():
                F.append([-z,-e]+([S[i+1][b+1]] if b+1 in S[i+1] else []))
                F.append([-z,e]+([S[i+1][b]] if b in S[i+1] else []))
        # At the wrap point, 7-b blue neighbours remain, hence t=h-(7-b).
        for b,y in S[27-h].items():
            t=h-7+b
            for _,mask,z in choices:
                if t<0 or not(mask&(1<<t)):F.append([-y,-z])
        R=[[fresh() for _ in range(4)] for _ in seq]
        for i,j in enumerate(seq):
            for b,z in S[i].items():
                k=i-b
                if k<20:
                    for r in range(4):
                        F.append([-z,E[h,j],-W[k][r],R[i][r]])
        for i,j in combinations(range(27),2):
            for a in range(4):
                for b in range(a+1):
                    F.append([-R[i][a],-R[j][b],E[seq[i],seq[j]]])
    return F,E,p.top

def verify(model,E):
    blue=set(x for x in model if x>0)
    red_cycles=blue_paths=0
    for a,b,c,d,e,f in combinations(range(28),6):
        red_cycles+=all(E[x,y] not in blue for x,y in ((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
        blue_paths+=all(E[x,y] in blue for x,y in ((a,f),(b,f),(b,e),(c,e),(c,d)))
    mask=sum(1<<i for i,edge in enumerate(combinations(range(28),2)) if E[edge] not in blue)
    return red_cycles,blue_paths,hex(mask)
'''
module.write_text(source)
import importlib.util
spec=importlib.util.spec_from_file_location("search28",module)
s28=importlib.util.module_from_spec(spec);spec.loader.exec_module(s28)
profiles=[(int(a,16),int(b,16)) for a,b,_ in (l.split() for l in table.read_text().splitlines())]
for t in range(9):
    ws=[[(w>>(2*i))&3 for i in range(20)] for w,m in profiles if m&(1<<t)]
    common=[(i,j) for i,j in itertools.combinations(range(20),2) if all(w[i]>=w[j] for w in ws)]
    print("split",t,"words",len(ws),"shared forced-blue edges",len(common),flush=True)
for h in (8,0,4,7,1,6,2,5,3):
    start=time.monotonic()
    F,E,nv=s28.build(h)
    with Solver(name="cadical195",bootstrap_with=F) as s:
        s.conf_budget(3500)
        res=s.solve_limited()
        print("first full",h+1,"variables",nv,"clauses",len(F),"answer",res,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(time.monotonic()-start,2),flush=True)
        if res is True:
            print("tuple verification:",s28.verify(s.get_model(),E),flush=True)
            break
```
