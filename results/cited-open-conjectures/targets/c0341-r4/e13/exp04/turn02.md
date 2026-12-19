```python
from pathlib import Path
import sys
work=Path("/home/runner/work/_temp/w/punctured_H_xjaodmob")
sys.path.insert(0,str(work))
(work/"scan.py").write_text(r'''
from disks import *
from itertools import product,combinations
from pysat.solvers import Solver
import json,time

# A disk isomorphism must preserve the distinguished rim *edges*, not just its vertices.
def marked(e):
    _,g=disk(e)
    g=g.copy()
    for u,v in g.edges:
        g[u][v]["rim"]=max(u,v)<24 and (u-v)%24 in (1,23)
    return g
def motions(e,h):
    gm=nx.isomorphism.GraphMatcher(marked(e),marked(h),
        edge_match=lambda a,b:a["rim"]==b["rim"])
    ans=set()
    for m in gm.isomorphisms_iter():
        s=m[0]
        d=1 if (m[1]-s)%24==1 else -1
        assert all(m[j]==(s+d*j)%24 for j in range(24))
        ans.add((s,d))
    return sorted(ans)

def classes():
    reps=[]
    groups={}
    for e in eligible:
        for i,h in enumerate(reps):
            if motions(e,h):
                groups[h].append(e)
                break
        else:
            reps.append(e)
            groups[e]=[e]
    autos={e:motions(e,e) for e in reps}
    return reps,groups,autos
def comp(a,b):
    s,d=a;t,f=b
    return ((s+d*t)%24,d*f)
def inv(a):
    s,d=a
    return (-s*d%24,d)
def cases(reps,groups,autos):
    for i,e in enumerate(reps):
        for h in reps[i:]:
            seen=set()
            for s in list(range(1,24,2))+list(range(0,24,2)):
                for d in (1,-1):
                    if (s,d) in seen: continue
                    orbit={comp(a,comp((s,d),b)) for a in autos[h] for b in autos[e]}
                    if e==h: orbit|={inv(c) for c in orbit}
                    seen |= orbit
                    mult=len(orbit)*len(groups[e])*len(groups[h])*(1 if e==h else 2)
                    yield e,h,s,d,mult
            assert len(seen)==48

def chains(G):
    core={v for v in G if G.degree(v)!=2}|{0,1}
    done=set()
    ps=[]
    for u in sorted(core):
        for v in sorted(G[u]):
            if edge(u,v) in done: continue
            p=[u,v]
            while p[-1] not in core:
                x,y=p[-2:]
                p.append(next(z for z in G[y] if z!=x))
            done.update(edge(a,b) for a,b in zip(p,p[1:]))
            ps.append(p)
    assert len(done)==G.number_of_edges()
    return sorted(core),ps

def cyclemap(G):
    core,ps=chains(G)
    ix={v:i for i,v in enumerate(core)}
    def lit(v,c): return 1+ix[v]*11+c%11
    cnf=[[lit(0,0)],[lit(1,1)]]
    for v in core:
        cnf.append([lit(v,c) for c in range(11)])
        cnf.extend([-lit(v,a),-lit(v,b)] for a,b in combinations(range(11),2))
    for p in ps:
        u,v=p[0],p[-1]
        l=len(p)-1
        ds=sorted({(2*j-l)%11 for j in range(l+1)})
        if len(ds)==11: continue
        for a,b in [(u,v),(v,u)]:
            for c in range(11):
                cnf.append([-lit(a,c)]+[lit(b,c+t) for t in ds])
    with Solver(name="g4",bootstrap_with=cnf) as sat:
        if not sat.solve(): return None
        mod=set(sat.get_model())
    col={v:next(c for c in range(11) if lit(v,c) in mod) for v in core}
    for p in ps:
        l=len(p)-1
        j=next(j for j in range(l+1) if (col[p[0]]+2*j-l-col[p[-1]])%11==0)
        for k,v in enumerate(p[1:-1],1):
            col[v]=(col[p[0]]+2*min(j,k)-k)%11
    assert set(col)==set(G) and all((col[a]-col[b])%11 in (1,10) for a,b in G.edges)
    return [col[v] for v in range(len(G))]

if __name__=="__main__":
    reps,groups,autos=classes()
    print("disk classes",[(e,groups[e],autos[e]) for e in reps],flush=True)
    jobs=list(cases(reps,groups,autos))
    assert sum(j[-1] for j in jobs)==19200
    print("representative count",len(jobs),flush=True)
    start=time.monotonic()
    stats=Counter()
    first=Counter()
    with open(__file__+".jsonl","w") as out:
        for idx,(e,h,s,d,mult) in enumerate(jobs):
            G=glue(e,h,s,d)
            assert nx.check_planarity(G)[0]
            og=int(oddg(G))
            col=cyclemap(G) if og>=13 else None
            cat=(og,col is not None)
            stats[cat]+=mult
            first[cat]+=1
            out.write(json.dumps([e,h,s,d,mult,og,col])+"\n")
            if idx%80==0:
                out.flush()
                print("case",idx,e,h,s,d,"stats",stats,round(time.monotonic()-start,1),flush=True)
            if time.monotonic()-start>235:
                print("time slice; stopped at",idx,flush=True)
                break
    print("total",stats,"representatives",first,flush=True)
''')
import runpy
runpy.run_path(str(work/"scan.py"),run_name="__main__")
```
