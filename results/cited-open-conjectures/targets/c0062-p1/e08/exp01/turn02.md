```python
from pathlib import Path
import gzip
import json
import time
import numpy as np

root = Path("hl15-9_uijuc_")
assert len(list(root.glob("*.json.gz"))) == 176
runner = r'''
def signcounts(v):
    neg = int(np.count_nonzero(v < 0))
    nonzero = int(np.count_nonzero(v))
    return np.array([nonzero-neg, v.size-nonzero, neg], dtype=np.int64)

def test_entry(A, mu, r):
    N, M = len(A)-1, max(map(len, A))-1
    nmu = sum(i*a for i, a in enumerate(mu))
    loq = next(i for i, row in enumerate(A) if row)
    lot = next(j for j, a in enumerate(A[loq]) if a)
    ii, jj, aa = zip(*[(i,j,a) for i,row in enumerate(A)
                        for j,a in enumerate(row) if a])
    ii, jj, aa = np.array(ii), np.array(jj), np.array(aa, dtype=object)
    fixed = np.empty((15, N+1, M), dtype=object)
    tail = np.zeros((15, 15, N+1), dtype=object)
    hist = np.zeros(3, dtype=np.int64)
    newton = np.zeros(3, dtype=np.int64)
    failures, samples = [], {}
    holes = low_mismatches = degree_mismatches = 0

    # k=M+1,...,M+15 also provide every lattice value needed at total
    # order <=14 in both kinds of Newton chamber.
    for k in range(1, max(15, M+15)+1):
        v = np.zeros(N*k+M+1, dtype=object)
        np.add.at(v, ii*k+jj, aa)
        for p in range(15):
            np.cumsum(v, out=v)
            assert v[-1] == 0, ("division", r, mu, k, p)
            v = v[:-1]
        if k <= M or (r == 5 and mu in ((6,4,3,2),(5,5,5))):
            nz = np.flatnonzero(v)
            assert len(nz)
            L, H = int(nz[0]), int(nz[-1])
            if k <= M:
                hist += signcounts(v[L:H+1])
                holes += H-L+1-len(nz)
                low_mismatches += int(L != k*loq+lot)
                degree_mismatches += int(H != k*N+nmu or v[H] != 1)
                if np.any(v < 0) and len(failures) < 3:
                    d = int(np.flatnonzero(v < 0)[0])
                    failures.append(["actual", k, d, int(v[d])])
            if r == 5 and mu in ((6,4,3,2),(5,5,5)) and k in (1,2,7,30,31,45):
                mid = (L+H)//2
                samples[k] = [L,H,v[L:L+4].tolist(),mid,v[mid]]
                if mu == (5,5,5) and k == 30:
                    assert v[1605] == 7649649455461
        if M < k <= M+15:
            z = k-M-1
            rect = np.zeros((N+1)*k, dtype=object)
            assert len(v) <= len(rect)
            rect[:len(v)] = v
            rect = rect.reshape(N+1,k)
            fixed[z] = rect[:,:M]
            for x in range(z+1):
                tail[x,z-x] = rect[:,M+x]

    def count_layer(v, kind, a, b=None):
        nonlocal newton
        h = signcounts(v)
        newton += h
        if h[2] and len(failures) < 3:
            idx = tuple(map(int, np.argwhere(v < 0)[0]))
            failures.append([kind,a,b,idx,int(v[idx])])

    f = fixed
    for a in range(15):
        count_layer(f[0], "fixed_s_difference", a)
        if a < 14:
            f = f[1:] - f[:-1]
    g = tail
    for b in range(15):
        line = g[:15-b,0]
        for a in range(15-b):
            count_layer(line[0], "tail_difference", a, b)
            if a+b < 14:
                line = line[1:] - line[:-1]
        if b < 14:
            g = g[:,1:] - g[:,:-1]
    assert sum(newton) == (N+1)*(15*M+120)
    return dict(N=N,M=M,lo=[loq,lot],finite=hist.tolist(),newton=newton.tolist(),
                holes=holes,low_mismatches=low_mismatches,
                degree_mismatches=degree_mismatches,failures=failures,samples=samples)

def run_batch(seconds):
    stamp = time.monotonic()
    files = list(root.glob("*.json.gz"))
    mu_of = lambda f: tuple(map(int,f.name.split(".")[0].split("-")))
    focus, ctrl = (6,4,3,2), (5,5,5)
    files.sort(key=lambda f: (0 if mu_of(f)==focus else 1 if mu_of(f)==ctrl
                              else 2 if len(mu_of(f))<=3 else 3, mu_of(f)))
    dst = root/"certificates"
    dst.mkdir(exist_ok=True)
    total = 0
    for f in files:
        mu = mu_of(f)
        path = dst/(f.name.split(".")[0]+".json")
        if path.exists():
            continue
        with gzip.open(f,"rt") as fp:
            block = json.load(fp)
        results = [test_entry(A, mu, r) if A else None for r,A in enumerate(block)]
        with path.open("x") as fp:
            json.dump(results, fp)
        total += 1
        if mu in (focus,ctrl):
            print("lambda=(10,5), mu=",mu,results[5],flush=True)
        for r,v in enumerate(results):
            if v and v["failures"]:
                print("inspect",mu,r,v["failures"],flush=True)
        if total%20 == 0:
            print("finished",total,"targets this batch;",round(time.monotonic()-stamp,1),"s",
                  flush=True)
        if time.monotonic()-stamp >= seconds:
            break
    records = [(tuple(map(int,p.stem.split("-"))),json.loads(p.read_text()))
               for p in dst.glob("*.json")]
    print("complete targets:",len(records),"/176; elapsed:",round(time.monotonic()-stamp,1))
    for label,vals in [
        ("three-variable (10,5)",[v[5] for mu,v in records if len(mu)<=3 and v[5]]),
        ("whole completed block",[x for mu,v in records for x in v if x])]:
        if vals:
            print(label,"nonzero entries",len(vals),
                  "finite (+,0 interior,-)",np.sum([x["finite"] for x in vals],axis=0),
                  "Newton (+,0,-)",np.sum([x["newton"] for x in vals],axis=0),
                  "low/high support prediction exceptions",
                  sum(x["low_mismatches"] for x in vals),
                  sum(x["degree_mismatches"] for x in vals),flush=True)
'''
script = root/"chamber_test.py"
with script.open("x") as fp:
    fp.write(runner)
exec(runner)
run_batch(205)
```
