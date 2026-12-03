```python
from pathlib import Path
import importlib.util
import networkx as nx
import time, json
from collections import Counter

helper = next(Path(".").glob("res14_*.py"))
spec = importlib.util.spec_from_file_location("res14", helper)
M = importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)

def guard_screen(s):
    # With h stationary, easy components of K can be cleared by one
    # mobile cop, who can walk there after seeing the robber's component.
    # In these orders at most one component of K is nondismantlable.
    hard = [sorted(v+1 for v in C) for C in nx.connected_components(s.K)
            if not M.dismantlable(s.K.subgraph(C))]
    assert len(hard) == 1
    C = hard[0]
    A,n = s.A,s.n
    E,F = {},{}
    for p in range(n):
        for r in C:
            if p==r or A[p][r]==1:
                E[p,r] = -1
            else:
                E[p,r] = s.var()
                s.cl([-E[p,r],-A[p][r]])
        s.cl([E[p,r] for r in C])
        for r in C:
            f = F[p,r] = s.var()
            s.cl([-f,*[E[p,t] for t in C if t==r or A[t][r]==1]])
    for p in range(n):
        for q in range(n):
            a = 1 if p==q else A[p][q]
            if a != -1:
                for r in C: s.cl([-E[p,r],-a,F[q,r]])

def contains_p6(K):
    def go(p,avail):
        return len(p)==6 or any(go(p+[v],avail-set(K[p[-1]]))
                   for v in avail.intersection(K[p[-1]]))
    return any(go([v],set(K)-{v}) for v in K)

if __name__=="__main__":
    print("helper",helper,"cases",[(d,len(M.cases(d))) for d in (7,6)],flush=True)
    total = time.monotonic()
    results = []
    for d in (7,6):
        counts = Counter()
        for i,K in M.cases(d):
            if time.monotonic()-total>245: break
            if contains_p6(K):
                counts["P6-in-K"] += 1
                results.append((d,i,"P6-in-K"))
                continue
            t = time.monotonic()
            s = M.Search(K,d,1)
            guard_screen(s)
            status,val = s.run(3.0 if d==7 else 1.8)
            s.S.delete()
            results.append((d,i,status))
            counts[status] += 1
            if status=="MODEL": print("model",d,i,val,flush=True)
            if sum(counts.values())%10==0 or time.monotonic()-t>6:
                print(d,i,dict(counts),"elapsed",round(time.monotonic()-total,1),flush=True)
        print("degree",d,dict(counts),flush=True)
    import tempfile
    with tempfile.NamedTemporaryFile(mode="w",dir=".",prefix="guard14_",suffix=".py",delete=False) as f:
        f.write(Path("script.py").read_text())
        print("guard helper",Path(f.name).name)
    with tempfile.NamedTemporaryFile(mode="w",dir=".",prefix="status14_",suffix=".json",delete=False) as f:
        json.dump(results,f)
        print("case log",Path(f.name).name)
```
