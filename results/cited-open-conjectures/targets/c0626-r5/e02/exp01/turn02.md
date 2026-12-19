```python
from itertools import product, permutations
from collections import defaultdict
from functools import lru_cache

P = [(x,y) for x,y in product(range(3), repeat=2) if (x,y)!=(0,0)]
AB = list(product(range(3), repeat=2))
words = [tuple((a*x+b*y)%3 for x,y in P) for a,b in P]

def transform(row, flip, h):
    # Flip the sign first, then add h times the new sign to the tag.
    out = [0]*6
    for i,n in enumerate(row):
        s = flip*(1 if i<3 else -1)
        out[3*(s<0)+(i+s*h)%3] += n
    return tuple(out)

@lru_cache(None)
def local(row):
    d = {(0,0,0)}
    for i,n in enumerate(row):
        for _ in range(n):
            d |= {(j+1,(r+(1 if i<3 else -1))%3,(t+i)%3)
                  for j,r,t in d if j<15}
    return tuple(tuple(sorted((j,t) for j,r,t in d if r==v)) for v in range(3))

B = 24
FULL = (1<<(3*B))-1
CAP = sum(((1<<16)-1)<<(t*B) for t in range(3))

@lru_cache(maxsize=200000)
def step(d, choices):
    # Bit B*t+j represents tag t at length j. Local lengths are at most 6.
    rot = (d, ((d<<B)&FULL)|(d>>(2*B)), ((d<<(2*B))&FULL)|(d>>B))
    out = 0
    for j,t in choices:
        out |= rot[t]<<j
    return out & CAP

def indexed_count(rows, extra):
    import numpy as np
    # Subtract the unique word in W matching the vector at (1,0),(0,1).
    ix,iy = P.index((1,0)),P.index((0,1))
    other = [i for i in range(8) if i not in (ix,iy)]
    terms = []
    for i,row in enumerate(rows):
        for z,n in enumerate(row):
            s = 1 if z<3 else -1
            g = tuple((s*((i==j)-(i==ix)*P[j][0]-(i==iy)*P[j][1]))%3
                      for j in other)+(z%3,)
            terms.extend([g]*n)
    terms += [(0,)*7]*4 + [(0,)*6+(extra,)]
    assert len(terms)==29
    F = np.zeros((16,)+(3,)*7,dtype=np.int64)
    F[(0,)*8] = 1
    for g in terms:
        F[1:] += np.roll(F[:-1], g, axis=tuple(range(1,8)))
    return int(F[(15,)+(0,)*7])

for extra in (0,1):
    forbid = ({(j,0) for j in range(10,16)} if not extra else
              {(j,0) for j in range(11,16)} | {(j,2) for j in range(10,15)})
    bad = [sum(1<<(B*((t-c)%3)+j) for j,t in forbid) for c in range(3)]

    reps = set()
    for row in product(range(3),repeat=6):
        if all(row[:3]) or all(row[3:]):
            continue
        if any(row[i] and row[j+3] and (i+j+e)%3==0
               for i,j in product(range(3),repeat=2) for e in {0,extra}):
            continue
        reps.add(min(transform(row,f,h) for f in (1,-1) for h in range(3)))
    bykind = defaultdict(list)
    for row in sorted(reps):
        bykind[(sum(row),local(row)[0])].append(row)
    kinds = sorted(bykind)
    assert max(n for n,_ in kinds)<=6

    good = []
    def visit(lo,left,total,d,ids):
        if not left:
            if total==24:
                good.append(ids)
            return
        for i in range(lo,len(kinds)):
            n,p = kinds[i]
            if total+left*n>24:
                break
            if total+n+(left-1)*kinds[-1][0]<24:
                continue
            nd = step(d,p)
            if not (nd & bad[0]):
                visit(i,left-1,total+n,nd,ids+(i,))
    visit(0,8,0,1,())

    # After restoring the eight independent sign choices, the eight local
    # shears h_i shift every selection for word w by exactly h.w. For the
    # word evaluated from (a,b), this is a*A+b*C. All nine (A,C) occur.
    keep = []
    for a,b in P:
        keep.append([sum(1<<v for v,(A,C) in enumerate(AB)
                         if allow & (1<<((a*A+b*C)%3))) for allow in range(8)])
    bases = 0
    live = [0]*9
    for ids in good:
        for ordered in sorted(set(permutations(ids))):
            for rows in product(*(bykind[kinds[i]] for i in ordered)):
                bases += 1
                for flips in product((1,-1),repeat=8):
                    valid = 511
                    live[0] += 9
                    for k,w in enumerate(words):
                        d = 1
                        for row,f,r in zip(rows,flips,w):
                            d = step(d,local(row)[(f*r)%3])
                        allow = sum(1<<c for c in range(3) if not (d & bad[c]))
                        valid &= keep[k][allow]
                        live[k+1] += valid.bit_count()
                        if not valid:
                            break
                    if valid:
                        for v,(A,C) in enumerate(AB):
                            if valid & (1<<v):
                                h = [A if p==(1,0) else C if p==(0,1) else 0 for p in P]
                                concrete = tuple(transform(row,f,s) for row,f,s in zip(rows,flips,h))
                                N = indexed_count(concrete,extra)
                                print("SURVIVOR", "points",P,"extras",[0]*4+[extra],
                                      "rows (+0,+1,+2,-0,-1,-2)",concrete,"indexed N15",N,flush=True)
                                assert N==0
    print("extra",extra,"zero-word multisets",len(good),"ordered orbit bases",bases,
          "live orientation/syndrome encodings after 0..8 nonzero words",live,
          "result","SAT" if live[-1] else "UNSAT",flush=True)
```
