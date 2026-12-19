```python
from pathlib import Path
import sys, gzip, hashlib, json
from time import monotonic
from collections import Counter

work = Path("/tmp/fivepartite-score24-tri76feb")
sys.path.insert(0, str(work))
src = (work / "local24.py").read_text()
assert src.count("    if case==(1,1,0):") == 1
# Try proving the two remaining triples even without assuming a separator.
# Normalize vertex 0 to have outdegree 9 by reversing the orientation.
src = src.replace("def formula(case,shape,radius=4):",
                  "def formula(case,shape,radius=4,uncut=False):")
src = src.replace("    if case==(1,1,0):", """    if uncut and case!=(1,1,0):
        lo(0,9)
        hi(0,9)
        outside4,outside5=[],[]
        for u in range(1,15):
            lo(u,3)
            hi(u,9)
            x,y=z.var(),z.var()
            outside4.append(x)
            outside5.append(y)
            lo(u,4,x)
            hi(u,8,x)
            lo(u,5,y)
            hi(u,7,y)
        z.card(outside4,case[1]-1)
        z.card(outside5,case[1]-1+case[2])
    elif case==(1,1,0):""")
(work / "local24full.py").write_text(src)

runner = r'''
from local24full import *
from pathlib import Path
import gzip, hashlib, json
root = Path(__file__).parent
def tag(case,shape,uncut):
    return ("full" if uncut else "cut")+"_"+"".join(map(str,case))+"_"+"-".join(map(str,shape))
def pack(path,lines):
    h=hashlib.sha256()
    with gzip.open(path,"wb",compresslevel=1) as f:
        for line in lines:
            b=(line+"\n").encode("ascii")
            f.write(b)
            h.update(b)
    return h.hexdigest()
def run(case,shape,uncut=True,budget=18000):
    name=tag(case,shape,uncut)
    z,a,s=formula(case,shape,uncut=uncut)
    with Glucose4(bootstrap_with=z.cl,with_proof=True) as g:
        g.conf_budget(budget)
        result=g.solve_limited()
        conflicts=g.accum_stats()["conflicts"]
        if result is None:
            return ("timeout",conflicts)
        if result:
            m=set(g.get_model())
            out=[sum(1<<v for v in V if u!=v and a[u,v] in m) for u in V]
            assert all(d<=12 for d in map(int.bit_count,out))
            for u in V:
                peers=[v for v in V if u!=v and not ((out[u]>>v | out[v]>>u)&1)]
                assert len(peers)==2
                i,j=peers
                assert not ((out[i]>>j | out[j]>>i)&1)
            assert all(not ((out[u]>>v)&(out[v]>>u)&1) for u,v in combinations(V,2))
            ms=[min(d,12-d) for d in map(int.bit_count,out)]
            cycle=ham(out)
            cert=dict(case=case,shape=shape,rows=out,semidegrees=ms,
                      score=sum((24,24,15,8,3,0,0)[m] for m in ms),cycle=cycle)
            (root/(name+".model.json")).write_text(json.dumps(cert))
            print("SURVIVOR",name,cert,flush=True)
            return ("Hamiltonian survivor" if cycle else "non-Hamiltonian survivor",conflicts)
        proof=g.get_proof()
    def dimacs():
        yield f"p cnf {z.n} {len(z.cl)}"
        for c in z.cl:
            yield " ".join(map(str,c))+" 0"
    hashes=[pack(root/(name+".cnf.gz"),dimacs()),pack(root/(name+".drup.gz"),proof)]
    (root/(name+".meta.json")).write_text(json.dumps(dict(hashes=hashes,lines=len(proof),
                                                       conflicts=conflicts,clauses=len(z.cl))))
    return ("UNSAT",conflicts)
'''
(work / "runner24.py").write_text(runner)
from runner24 import run, cases, shapes
start = monotonic()
for c in cases:
    results = Counter()
    unresolved = []
    for sh in shapes:
        result, conflicts = run(c, sh)
        results[result] += 1
        if result != "UNSAT":
            unresolved.append((sh,result,conflicts))
    print("unrestricted",c,dict(results),"unresolved",unresolved,
          "elapsed",round(monotonic()-start,1),flush=True)
```
