```python
from pathlib import Path
from collections import Counter
import sys, json, zipfile, hashlib, time

root = Path("/tmp/fivepartite-r12-z08d0wv0")
sys.path.insert(0, str(root))
import r12 as r

jobs = [(s,h,n3,n4,w) for s in r.shapes
        for n3,n4 in [(2,3),(3,1)]
        for h in ((4,5) if n3==2 else (3,4,5))
        for w in r.rolewords(s,h)]
assert len(jobs)==len(set(jobs))==1521
start=time.monotonic()
stats=Counter()
records=[]
proofs=root/"exchange-first-pass.zip"

def check_model(out, word, n3, n4, shape):
    full=(1<<15)-1
    incoming=[sum(1<<j for j in r.V if out[j]>>i&1) for i in r.V]
    cls=[full & ~(out[i]|incoming[i]) for i in r.V]
    assert len(set(cls))==5 and all(c.bit_count()==3 for c in cls)
    assert all(cls[j]==cls[i] for i in r.V for j in r.V if cls[i]>>j&1)
    assert all(not(out[i] & incoming[i]) and not(out[i]>>i&1) for i in r.V)
    ms=[min(x.bit_count(),y.bit_count()) for x,y in zip(out,incoming)]
    assert min(ms)>=3 and ms.count(3)<=n3 and sum(m<=4 for m in ms)<=n3+n4
    assert all(not(out[i]>>j&1) for i in r.V for j in r.V if word[i]+word[j]=="AB")
    assert all(out[i]>>j&1 for i,j in enumerate(r.successor(shape)))
    # Exact endpoint recurrence for simple directed paths rooted at 0.
    dp=[0]*(1<<15)
    dp[1]=1
    for mask in range(3,1<<15,2):
        pend=mask & ~1
        while pend:
            v=pend & -pend
            pend-=v
            if dp[mask^v] & incoming[v.bit_length()-1]:
                dp[mask]|=v
    return ms,dp[-1],dp[-1]&incoming[0]

with zipfile.ZipFile(proofs,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=2) as z:
    for idx,(s,h,n3,n4,w) in enumerate(jobs):
        if time.monotonic()-start>252:
            break
        f,arc=r.build(s,w,n3,n4)
        with r.Glucose4(bootstrap_with=f.cnf,with_proof=True) as sol:
            sol.conf_budget(6000)
            res=sol.solve_limited()
            conf=sol.accum_stats()["conflicts"]
            rec=dict(id=idx,shape=s,h=h,n3=n3,n4=n4,word=w,conflicts=conf)
            if res is False:
                proof=[line for line in (sol.get_proof() or []) if not line.startswith("d")]
                if "0" not in proof:
                    proof.append("0")
                proof=proof[:proof.index("0")+1]
                count=r.replay(f.cnf,proof)
                data=("\n".join(proof)+"\n").encode()
                z.writestr(f"{idx}.rup",data)
                rec.update(status="UNSAT",rup=count,sha256=hashlib.sha256(data).hexdigest())
            elif res is True:
                positive=set(x for x in sol.get_model() if x>0)
                def val(a):
                    return a if type(a) is bool else ((abs(a) in positive)==(a>0))
                out=[sum(1<<j for j in r.V if val(arc[i,j])) for i in r.V]
                ms,ends,closed=check_model(out,w,n3,n4,s)
                rec.update(status="SAT-Ham" if closed else "SAT-nonHam",
                           out=out,semidegrees=ms,path_ends=ends,closing_ends=closed,
                           weight=sum((48,48,30,13,6,0,0)[m] for m in ms))
                if not closed:
                    print("EXPLICIT LOCAL OBSTRUCTION:",rec,flush=True)
            else:
                rec.update(status="budget")
        records.append(rec)
        stats[n3,n4,rec["status"]]+=1
        if rec["status"]=="SAT-nonHam" or (idx+1)%300==0:
            print("processed",idx+1,dict(stats),"seconds",round(time.monotonic()-start,1),flush=True)
        if rec["status"]=="SAT-nonHam":
            break
    z.writestr("manifest.json",json.dumps(records,separators=(",",":")))

print("jobs processed / total:",len(records),len(jobs),"by triple and outcome:",dict(stats))
print("RUP additions:",sum(x.get("rup",0) for x in records))
print("pending IDs (first 40):",([x["id"] for x in records if x["status"]!="UNSAT"]+
                                  list(range(len(records),len(jobs))))[:40])
print("proof archive:",proofs,"bytes:",proofs.stat().st_size)
```
