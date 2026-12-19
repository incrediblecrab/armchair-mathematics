```python
from pathlib import Path
from time import monotonic
import importlib.util
import sympy as sp

path = Path("rectseed_exact_experiment_615.py")
if not path.is_file():
    print("Previous experiment module not persisted; standalone reconstruction needed.")
else:
    spec = importlib.util.spec_from_file_location("seed", path)
    seed = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(seed)

    start = monotonic()
    F3 = seed.run((10,9,8),(9,9,9),3)
    print("s=3 completed in",round(monotonic()-start,2),"seconds",flush=True)

    E = seed.Experiment((13,12,11),(12,12,12),4)
    B,T = E.B,E.T
    count = (B+2)//2
    print("s=4: B,T, number of q nodes, upper set:",B,T,count,len(E.upper),flush=True)

    # Each row is an independently exact, balanced base-q^k evaluation.
    # Save completed rows atomically so a per-run time limit cannot lose them.
    from tempfile import NamedTemporaryFile
    import json
    from hashlib import sha256
    cache = Path("rectseed_13_12_11_rows_615")
    cache.mkdir(exist_ok=True)
    def row(q):
        target = cache / f"q{q}.json"
        if target.is_file():
            r = [int(x,16) for x in json.loads(target.read_text())]
            assert len(r)==T+1 and all(abs(x)<=E.bound*(q**(B+1)-1)//(q-1) for x in r)
            return r
        k,t = B,q**B
        while t <= 4*E.bound*q**B:
            k+=1
            t*=q
        y = E.evaluate(q,k)
        r = []
        for i in range(T+1):
            c = y%t
            if 2*c>t: c-=t
            assert abs(c)<=E.bound*(q**(B+1)-1)//(q-1)
            r.append(c)
            y=(y-c)//t
        assert y==0
        with NamedTemporaryFile(mode="w",dir=cache,delete=False) as tmp:
            json.dump([hex(x) for x in r],tmp)
        Path(tmp.name).replace(target)
        return r
    nodes = list(range(2,2+count))
    # Time both ends before committing to an estimate.
    elapsed = []
    for q in [nodes[0],nodes[-1]]+nodes[1:-1]:
        if elapsed and monotonic()-start+1.5*max(elapsed)>255:
            break
        then=monotonic()
        r=row(q)
        elapsed.append(monotonic()-then)
        if len(elapsed)<=2 or len(elapsed)%10==0:
            print("s=4 rows, q, row seconds, elapsed:",len(elapsed),q,
                  round(elapsed[-1],2),round(monotonic()-start,2),flush=True)
    print("s=4 exact rows on disk:",sum((cache/f"q{q}.json").is_file() for q in nodes),
          "of",count,flush=True)
```
