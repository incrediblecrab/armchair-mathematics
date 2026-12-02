```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/dual_chow_lifts_kqmxcd2v")
sys.path.insert(0, str(work))
from lift import *

batch_source = r'''
from lift import *
from pathlib import Path
from itertools import groupby
import gc, json, time

ROOT = Path(__file__).parent
IDENT = (1,2,4,8)
GLGEN = ((2,4,8,1),(3,2,4,8))

def group(gens):
    done = {IDENT}
    todo = [IDENT]
    while todo:
        a = todo.pop()
        for b in gens:
            c = tuple(lin(b,v) for v in a)
            if c not in done:
                done.add(c)
                todo.append(c)
    return done

GL = sorted(group(GLGEN))
assert len(GL)==20160 and len(group(FGEN))==1344

def image(g,m):
    return sum(1<<(lin(g,b.bit_length())-1) for b in bits(m))

@cache
def thin_reps(size):
    unseen = {m for m in range(32768) if m.bit_count()==size and rank[m]==4}
    reps = []
    while unseen:
        t = min(unseen)
        orb = {t}
        todo = [t]
        while todo:
            a = todo.pop()
            for g in GLGEN:
                u = image(g,a)
                if u not in orb:
                    orb.add(u)
                    todo.append(u)
        unseen.difference_update(orb)
        reps.append((t,len(orb)))
    return tuple(reps)

@cache
def stabilizer(T):
    st = [g for g in GL if image(g,T)==T]
    gens = []
    have = {IDENT}
    for g in st:
        if g not in have:
            gens.append(g)
            have = group(gens)
    assert len(have)==len(st)
    return tuple(gens)

def runbatch(T,h,gens,label,limit=260):
    reps = orbit_reps(T,h,gens)
    fpath = ROOT/(label+".jsonl")
    old = {}
    if fpath.exists():
        for line in fpath.read_text().splitlines():
            y,of,n,tests = json.loads(line)
            old[(y,tuple(of))] = tests
    tick = time.monotonic()
    with fpath.open("a",buffering=1) as out:
        for of,rows in groupby(reps,key=lambda row:row[1]):
            ev = None
            for y,_,n in rows:
                if (y,of) in old:
                    continue
                if ev is None:
                    ev = evaluator(T,of)
                tests = []
                for ret in (0,1):
                    for r in (9,11,13):
                        g = ev(y,r-4,bool(ret))
                        cert = sturm(g)
                        tests.append([r,ret,g,cert])
                        if cert != ((r-1)//2, (r-1)//2, 0, 0):
                            print("EXCEPTION",T,h,y,of,r,ret,g,cert,flush=True)
                print(json.dumps([y,of,n,tests],separators=(",",":")),file=out)
                old[(y,of)] = tests
                if time.monotonic()-tick>limit:
                    print("checkpoint",label,len(old),"/",len(reps),flush=True)
                    return False
            del ev
            gc.collect()
    certs = Counter((r,tuple(c)) for tests in old.values() for r,ret,g,c in tests)
    assert len(old)==len(reps)
    print(label,"orbits",len(reps),"labeled",sum(n for _,_,n in reps),
          "certificates",sorted(certs.items()),"seconds",round(time.monotonic()-tick,2),flush=True)
    return True
'''
(work/"batch.py").write_text(batch_source)
from batch import *
start = time.monotonic()
for h in (1,2):
    if not runbatch(FANO,h,FGEN,f"fano_{h}",limit=max(1,240-(time.monotonic()-start))):
        break
else:
    for size in (6,7,8):
        reps = thin_reps(size)
        print("spanning thin size",size,"orbit reps (mask,orbit size)",reps,flush=True)
    for T,n in thin_reps(6):
        gens = stabilizer(T)
        assert len(group(gens))*n==len(GL)
        print("six-thin pilot plan",T,[len(orbit_reps(T,h,gens)) for h in (1,2)],flush=True)
```
