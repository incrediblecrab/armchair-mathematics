```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

def sums(x,y,z):
    return (x+y,x+z,y+z,x+y+z)

C = sorted({tuple(s//8 for s in sums(*g)) for g in product(range(8),repeat=3)})
D = np.array(list(product(range(4),repeat=4)),dtype=int)
base = np.array([64,16,4,1])
T = []
for sign in (1,-1):
    tr = []
    for c in C:
        cols = []
        for g in product(range(2),repeat=3):
            q = np.array(sums(*g))
            v = q+c
            cols.append(256*C.index(tuple(v//2))+((D+sign*(q-v%2))%4)@base)
        tr.extend(np.array(cols).T)
    T.append(np.array(tr))
# Normalize the defect by subtracting (k mod 2)*FINAL carry, not initial
# carry. Every final carry has a self-loop digit, so ALL normalized
# supports (including the off-diagonal ones) are nested for all k.
ear = np.full((len(C),len(C),256),100,np.int8)
for i,c in enumerate(C):
    seen = np.zeros(256*len(C),bool)
    seen[256*i] = True
    for k in range(10):
        for j,f in enumerate(C):
            assert any(tuple((np.array(sums(*g))+f)//2)==f
                       for g in product(range(2),repeat=3))
            ids = ((D+(k%2)*np.array(f))%4)@base
            d = seen[256*j+ids]
            assert np.all(d[ear[i,j]<k])
            ear[i,j,d] = np.minimum(ear[i,j,d],k)
        nxt = np.zeros_like(seen)
        nxt[T[k%2][seen].ravel()] = True
        seen = nxt
assert ear.max()==9

# Split the 256 normalized labels P=r+8*s, h=(1+8*(k%2))*s,
# into four DISJOINT sheets P=p+64*b. One must have >=41 cells.
# Unlike arbitrary representatives, constant-sheet lifts are coherent.
# Each final carry gives a different possible quadruple on that sheet.
g = np.array(list(combinations_with_replacement(range(64),3)))
sv = np.array(sums(*g.T)).T
c = np.array(sums(*(g%8).T)).T//8
ci = np.zeros(len(g),int)
for i,t in enumerate(C):
    ci[(c==t).all(axis=1)] = i
one = np.uint64(1)<<np.arange(64,dtype=np.uint64)
singles = np.bitwise_or.reduce(one[g],axis=1)
arity = np.array([1,1,1,2])
card = CardEnc.atleast(list(range(1,65)),41,top_id=64,encoding=EncType.cardnetwrk)
for b in range(4):
    masks, starts = [], []
    for j,f in enumerate(C):
        raw = sv+8*(f-c)
        p = raw%64
        defect = (-raw//64 - b*arity)%4 if False else (-(raw//64)-b*arity)%4
        masks.append(singles | np.bitwise_or.reduce(one[p],axis=1))
        starts.append(ear[ci,j,defect@base])
    m,idx = np.unique(np.concatenate(masks), return_inverse=True)
    when = np.full(len(m),100,np.int8)
    np.minimum.at(when,idx,np.concatenate(starts))
    # Insert shortest edges first. Stop as soon as a subset suffices.
    weight = np.fromiter((int(v).bit_count() for v in m),np.uint8,count=len(m))
    print("sheet",b,"distinct edges by earliest k",sorted(Counter(when.tolist()).items()),flush=True)
    for k in (3,4,5,6,7,8,9):
        ok = None
        for width in (4,5,7):
            use = m[(when<=k)&(weight<=width)]
            if not len(use):
                continue
            with Solver(name='cadical195',bootstrap_with=card.clauses) as s:
                for v in use.tolist():
                    e = []
                    while v:
                        bit = v & -v
                        e.append(-bit.bit_length())
                        v ^= bit
                    s.add_clause(e)
                s.conf_budget(14000 if width<7 else 35000)
                ok = s.solve_limited()
                if ok is False:
                    break
                if ok is True:
                    model = {v-1 for v in s.get_model() if 1<=v<=64}
                    mask = np.uint64(sum(1<<p for p in model))
                    if not np.any((m[when<=k]&mask)==m[when<=k]):
                        break
        print(" k",k,"width",width,"edges used",len(use),"goal 41",
              "UNSAT" if ok is False else "SAT" if ok else "UNKNOWN",flush=True)
        if ok is False:
            break
```
