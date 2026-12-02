```python
from pathlib import Path
import tempfile, os, sys
work = Path(tempfile.mkdtemp(prefix="offset_lifts_", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
import itertools
from collections import Counter
import numpy as np

ALL = (1 << 15) - 1
def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()
        m ^= v

def basis(m):
    span, out = {0}, []
    for b in bits(m):
        if b not in span:
            out.append(b)
            span |= {z ^ b for z in span}
    return out

def group():
    perms = []
    for p in itertools.permutations(range(1,16),4):
        image = [0]
        for v in p:
            if v in image: break
            image += [a ^ v for a in image]
        else:
            perms.append(image[1:])
    p = np.array(perms, dtype=np.uint16)
    assert p.shape == (20160,15)
    one = np.left_shift(np.uint16(1),p-1)
    def table(cols):
        a = np.zeros((len(p),1 << cols.shape[1]),np.uint16)
        for i,col in enumerate(cols.T):
            n = 1 << i
            a[:,n:2*n] = a[:,:n] | col[:,None]
        return a
    return table(one[:,:8]), table(one[:,8:])

def subset_iter(m):
    a = m
    while a:
        yield a
        a = (a-1) & m

def main():
    lo,hi = group()
    G = np.arange(len(lo))
    def act(g,m): return lo[g,m&255] | hi[g,m>>8]
    Dseen = set()
    rows = []
    zero = 0
    hist = Counter()
    labelled = 0
    for D in range(1,ALL):
        if D in Dseen: continue
        images = act(G,D)
        Dseen.update(map(int,np.unique(images)))
        gD = G[images == D]
        bas = basis(D)
        piv = sum(1<<(b-1) for b in bas)
        free = list(bits(D ^ piv))
        # For any row on D, choose its unique representative zero on bas.
        evaluations = [sum(1<<(b-1) for b in bits(D) if (b&t).bit_count()%2)
                       for t in range(16)]
        correction = {e&piv:e for e in evaluations}
        cor = np.array([correction.get(i&piv,0) for i in range(ALL+1)],dtype=np.uint16)
        raw = [0]
        for b in free: raw += [z|(1<<(b-1)) for z in raw]
        Aseen = set()
        for A in subset_iter(ALL ^ D):
            if A in Aseen: continue
            images = act(gD,A)
            Aseen.update(map(int,np.unique(images)))
            if len(basis(A|D)) < 4: continue
            g = gD[images == A]
            zero += 1
            if not free: continue
            represented = set()
            count = 0
            for c in raw[1:]:
                if c in represented: continue
                z = act(g,c)
                orbit = set(map(int,np.unique(z ^ cor[z])))
                assert c in orbit and 0 not in orbit and not (orbit & represented)
                represented.update(orbit)
                rows.append((A,D,c,len(orbit),len(g)))
                labelled += (20160//len(g))*len(orbit)
                count += 1
            assert len(represented) == (1<<len(free))-1
            hist[len(free)] += count
    assert zero == 2050
    np.save("one.npy",np.array(rows,dtype=np.int32))
    print("base orbits",zero,"rank-one orbits",len(rows),"labelled sheared classes",labelled)
    print("rank-one orbit counts by thin nullity",sorted(hist.items()))
    print("sample rows (thick,thin,offset,offset orbit size,stabilizer size)",rows[:5])

if __name__ == "__main__": main()
'''
(work / "orbits.py").write_text(src)
os.chdir(work)
exec(compile(src,"orbits.py","exec"))
```
