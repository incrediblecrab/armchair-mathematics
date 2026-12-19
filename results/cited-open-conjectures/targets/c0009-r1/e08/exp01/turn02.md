```python
from pathlib import Path
import tempfile, subprocess, sys, shutil
w = Path("p10c3_rooted_eo0yus3x").resolve()
assert (w/"experiment.py").is_file()
print("Proof checkers:", {s:shutil.which(s) for s in ("drat-trim","gratgen","lrat-check")}, flush=True)

src = r'''
from experiment import *
from math import comb
from pysat.solvers import Solver

# Independently prove the one-orientation bounds used below. These instances
# use the literal subset definition, not the target's path-state encoding.
bounds = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18}
def lemmas():
    for k,m in bounds.items():
        tag = "ord_%d_%d"%(k,m)
        done = W/(tag+".checked")
        if done.exists():
            continue
        x = {e:i for i,e in enumerate(combinations(range(m),2),1)}
        def edge(i,j):
            return x[min(i,j),max(i,j)]
        f = CNF()
        for i,j,h in combinations(range(m),3):
            f.append([-edge(i,j),-edge(i,h),-edge(j,h)])
        order = [h//2 if h%2==0 else k-1-h//2 for h in range(k)]
        for t in combinations(range(m),k):
            f.append([edge(t[i],t[j]) for i,j in zip(order,order[1:])])
        cnf,pf = W/(tag+".cnf"),W/(tag+".drup")
        f.to_file(str(cnf))
        start=time.monotonic()
        with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
            timer=Timer(45,s.interrupt)
            timer.start()
            try:
                ans=s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
            print(tag,ans,round(time.monotonic()-start,2),flush=True)
            if ans is not False:
                continue
            s.prfile.seek(0)
            with pf.open("wb") as stream:
                shutil.copyfileobj(s.prfile,stream)
        verify(cnf,pf)
        done.write_text(digest(cnf)+" "+digest(pf)+"\n")

def strengthened():
    # Recover the unmodified construction and its exact symbolic ID map.
    import experiment
    orig = experiment.IDPool
    p = orig()
    experiment.IDPool = lambda:p
    try:
        f,sel = experiment.build()
    finally:
        experiment.IDPool = orig
    def old(*key):
        return p.obj2id.get(key)
    def edge(i,j):
        return old("blue",min(i,j),max(i,j))
    # A running threshold: at least h inputs seen. Positive implications
    # suffice for every use below (including the at-most constraints).
    def counts(lits,cap,tag):
        prev={}
        out=[]
        for t,lit in enumerate(lits):
            cur={}
            for h in range(1,min(cap,t+1)+1):
                z=p.id(("threshold",tag,t,h))
                cur[h]=z
                if h in prev:
                    f.append([-prev[h],z])
                if h==1:
                    f.append([-lit,z])
                else:
                    f.append([-lit,-prev[h-1],z])
            out.append(cur)
            prev=cur
        return out
    proved = {k:m for k,m in bounds.items() if (W/("ord_%d_%d.checked"%(k,m))).exists()}
    print("Independently checked ordered bounds:",proved,flush=True)
    for k,m in proved.items():
        for d in (0,1):
            for r in range(n):
                # Full prefix through r, or full suffix beginning at r.
                vs=list(range(r+1)) if d==0 else list(range(n-1,r-1,-1))
                if len(vs)<m:
                    continue
                zs = [old("I",k,d,min(v,r),max(v,r)) for v in vs]
                zs = [z for z in zs if z is not None]
                need=len(vs)-m+1
                assert len(zs)>=need
                # Delete all vertices that can start a k-path. Fewer than m
                # can survive, or the induced subgraph contradicts the lemma.
                f.extend(CardEnc.atleast(zs,bound=need,vpool=p,encoding=EncType.seqcounter).clauses)
                # The same deletion argument applies to each m-vertex window.
                for s in range(len(vs)-m+1):
                    window=vs[s:s+m]
                    literals=[old("I",k,d,min(v,r),max(v,r)) for v in window]
                    f.append([z for z in literals if z is not None])
    for v in V:
        for d in (0,1):
            vs=list(range(v+1,n)) if d==0 else list(range(v-1,-1,-1))
            table=counts([-edge(v,h) for h in vs],max(proved.values(),default=1),("red",v,d))
            for t,h in enumerate(vs):
                if t==0:
                    continue
                i,j=sorted((v,h))
                for k,m in proved.items():
                    z=old("O",10-k,d,i,j)
                    g=table[t-1].get(m)
                    if z and g:
                        # The available red neighbors of v lie strictly
                        # between i and j. A correctly oriented k-path on
                        # them extends the outside (10-k)-path to order 10.
                        f.append([-z,-g])
    return f,sel

def trial(seconds):
    f,sel=strengthened()
    cnf,pf=W/"strong.cnf",W/"strong.drup"
    f.to_file(str(cnf))
    print("joint strengthened",f.nv,len(f.clauses),digest(cnf),flush=True)
    start=time.monotonic()
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans=s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("joint",ans,"seconds",round(time.monotonic()-start,2),s.accum_stats(),flush=True)
        if ans is True:
            recount(set(s.get_model()))
        elif ans is False:
            s.prfile.seek(0)
            with pf.open("wb") as out:
                shutil.copyfileobj(s.prfile,out)
            print("proof",pf.stat().st_size,digest(pf),flush=True)

if __name__=="__main__":
    start=time.monotonic()
    lemmas()
    left=int(277-(time.monotonic()-start))
    if left>5:
        trial(min(left,215))
'''
(w/"strengthen.py").write_text(src,encoding="ascii")
subprocess.run([sys.executable,"-u",str(w/"strengthen.py")],check=True)
```
