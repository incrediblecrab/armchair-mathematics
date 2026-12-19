```python
import os, sys, pathlib, pickle, time
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
work = pathlib.Path("/tmp/pentagonal-c6vqgtlq")
sys.path.insert(0, str(work))
from pent import *

cases = pickle.loads((work/"cases.pkl").read_bytes())
done = pickle.loads((work/"done.pkl").read_bytes())
certfile = work/"certificates.pkl"
cert = pickle.loads(certfile.read_bytes()) if certfile.exists() else {}
jobs = [(s.bit_count()-len(seq)-1, len(seq), seq, G, P, s, raw)
        for seq,G,P,reps in cases for s,raw in reps if (seq,s) not in done]
start = time.monotonic()
for j,(_,t,seq,G,P,s,raw) in enumerate(sorted(jobs,key=lambda q:(q[0],q[1],q[5]))):
    if time.monotonic()-start > 235:
        break
    lo,hi,E,w,M = exact_fc(G,P,s)
    done[seq,s] = lo,hi
    cert[seq,s] = E,w,M
    if 2*sum(w) > 5*M:
        H,_ = repair(G,P,s)
        print("CROSSING",seq,E,w,M,"planar",nx.check_planarity(H)[0],flush=True)
        break
    if (j+1)%30 == 0:
        print("completed",j+1,"additional orbits in",round(time.monotonic()-start,1),"s",flush=True)
(work/"done.pkl").write_bytes(pickle.dumps(done))
certfile.write_bytes(pickle.dumps(cert))

for seq,G,P,reps in cases:
    for size in sorted({s.bit_count() for s,_ in reps}):
        rows = [(s,raw) for s,raw in reps if s.bit_count()==size]
        hist = Counter()
        best = None
        for s,raw in rows:
            if (seq,s) not in done:
                continue
            lo,hi = done[seq,s]
            hist[str(lo) if lo==hi else f"[{lo},{hi}]"] += raw
            if (seq,s) in cert and (best is None or lo>best[0]):
                best = (lo,s,cert[seq,s])
        uniform = F(len(G)+2*size,2+len(seq)+size)
        print("t,s",len(seq),size,"uniform",uniform,"exact distribution",dict(hist),
              "unfinished orbits",sum((seq,s) not in done for s,_ in rows),
              "best (ratio,mask,(edges,weights,M))",best,flush=True)
```
