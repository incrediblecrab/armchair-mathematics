```python
from six_closure_40_exp import *
import multiprocessing as mp
from functools import lru_cache

def short_paths(p, limit=4):
    # At the two unresolved cuts all six blocks are linearly contiguous.
    blocks = sorted(B, key=lambda b: (b[0]-p.c) % 40)
    assert blocks[0][0] == p.c

    @lru_cache(None)
    def projections(i, k, used):
        return sorted({tuple(s[r] for r in used)
                       for s in it.combinations(blocks[i], k)})

    extra = set()
    for word in it.combinations_with_replacement(range(6), 10):
        counts = tuple(word.count(i) for i in range(6))
        if sum(k > 0 for k in counts) < 3 or any(k > len(b) for k,b in zip(counts,blocks)):
            continue
        labels = [(i,r) for i,k in enumerate(counts) for r in range(k)]
        for q in (labels, labels[::-1]):
            path = [q[h//2 if h%2 == 0 else 9-h//2] for h in range(10)]
            cross = [(x,y) for x,y in zip(path,path[1:]) if x[0] != y[0]]
            if len(cross) > limit or any(abs(x[0]-y[0]) == 3 for x,y in cross):
                continue
            used = sorted({v for xy in cross for v in xy})
            index = {v:j for j,v in enumerate(used)}
            pairs = [(index[x],index[y]) for x,y in cross]
            choices = [projections(i,k,tuple(r for h,r in used if h == i))
                       for i,k in enumerate(counts)]
            for take in it.product(*choices):
                vals = tuple(it.chain.from_iterable(take))
                extra.add(tuple(sorted(p.edge(vals[j],vals[k]) for j,k in pairs)))
    return sorted(extra, key=lambda q:(len(q),q))

def run(c, conn):
    p = Problem(c, boundary=False, full=True)
    extra = short_paths(p)
    p.cl.extend(extra)
    conn.send(("encoding", c, p.n, len(p.cl), len(extra)))
    from pysat.solvers import Cadical195
    with Cadical195(bootstrap_with=p.cl) as solver:
        t = time.monotonic()
        ans = solver.solve()
        masks = p.extract(solver.get_model()) if ans else None
        z = cert(masks,c) if ans else None
        if ans:
            assert z == (0,0,0)
        conn.send(("result", c, ans, solver.accum_stats()["conflicts"],
                   round(time.monotonic()-t,2), z, masks))
    conn.close()

if __name__ == "__main__":
    ctx = mp.get_context("fork")
    for c in (0,7):
        recv,send = ctx.Pipe(False)
        proc = ctx.Process(target=run,args=(c,send))
        proc.start()
        send.close()
        proc.join(133)
        if proc.is_alive():
            proc.terminate()
            proc.join()
            print("timeout", c, flush=True)
        while recv.poll():
            try:
                print(recv.recv(),flush=True)
            except EOFError:
                break
        print("worker exit", c, proc.exitcode, flush=True)
        recv.close()
```
