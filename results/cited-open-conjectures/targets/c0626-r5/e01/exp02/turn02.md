```python
import itertools
import math
import numpy as np

# Every positive block size reduces modulo 3 to one of 1, 2, 3.
# Adding three coordinates in one block preserves a witness: for its
# fixed offset d, these choices add six terms and zero f-count modulo 3.
for d in range(3):
    y = (1 - d) % 3
    x = 2 - y
    assert (x - y + d) % 3 == 0 and 3*(x+y) == 6 and 3*y % 3 == 0

types = [m for m in itertools.combinations_with_replacement((1,2,3), 4)
         if sum(m) % 3 == 1]
print("reduced types:", types, flush=True)
# For the all-ones type at rank >= 7, some block has size >= 4, so
# (1,1,1,4) from turn 1 suffices. Only the sum-10 types remain.

V = np.array(list(itertools.product(range(3), repeat=4)), dtype=np.int16)
w = np.array([27,9,3,1], dtype=np.int16)
add = ((V[:,None] + V[None,:]) % 3) @ w
scale = (np.arange(3)[:,None,None] * V % 3) @ w
i,j = np.indices((81,81)).reshape(2,-1)
pair = np.array([add[scale[a,i],scale[b,j]]
                 for a,b in itertools.product(range(3),repeat=2)])
ALL = (1 << 81) - 1
ids = np.arange(81)

def mask(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(),"little")

def search(m):
    D = 2*sum(m)+1
    opts = {}
    for n,d in itertools.product(set(m), range(3)):
        R = {(0,0)}
        for _ in range(n):
            R = {((s+y)%3,L+y+(y-d)%3) for s,L in R for y in range(3)}
        for s in range(3):
            opts[n,s,d] = [L for t,L in R if t == s]
    hit = np.zeros((2,81,81),dtype=bool)
    for s,sv in enumerate(V):
        for d,dv in enumerate(V):
            lengths = 1
            for n,t,b in zip(m,sv,dv):
                old,lengths = lengths,0
                for L in opts[n,t,b]:
                    lengths |= old << L
            for z in range(2):
                hit[z,s,d] = (lengths >> (D-z)) & 1

    C = np.array(m)
    fixed = ids[:,None] == ((V*C % 3) @ w)[None,:]
    fixed[0] = False
    reject = fixed | hit[0]
    cheap = ids[:,None] == (((1-V)*C % 3) @ w)[None,:]
    assert not np.any(cheap & ~hit[1])
    cheap_pass = [[ALL ^ mask(cheap[s,add[b]]) for b in ids] for s in ids]
    full_pass = [[ALL ^ mask(hit[1,s,add[b]]) for b in ids] for s in ids]

    left = np.flatnonzero(~np.any([reject[9*i,pair[i]] for i in range(1,9)],axis=0))
    right = np.flatnonzero(~np.any([reject[i,pair[i]] for i in range(1,9)],axis=0))
    mixed = sorted((s for s in ids if s//9 and s%9),
                   key=lambda s:-int(reject[s].sum()))
    order = sorted(ids,key=lambda s:-int(hit[1,s].sum()))
    base = cheap_count = missing = 0
    first = None
    batch = max(1,80000//max(1,len(right)))
    for start in range(0,len(left),batch):
        chunk = left[start:start+batch]
        p,q = np.repeat(chunk,len(right)),np.tile(right,len(chunk))
        for s in mixed:
            if not len(p):
                break
            ok = ~reject[s,add[pair[s//9,p],pair[s%9,q]]]
            p,q = p[ok],q[ok]
        base += len(p)
        for i,j in zip(p,q):
            Bs = add[pair[ids//9,i],pair[ids%9,j]].tolist()
            marks = ALL
            for s,b in enumerate(Bs):
                marks &= cheap_pass[s][b]
                if not marks:
                    break
            cheap_count += marks.bit_count()
            for s in order:
                if not marks:
                    break
                marks &= full_pass[s][Bs[s]]
            missing += marks.bit_count()
            if marks and first is None:
                B = V[[i//81,i%81,j//81,j%81]].T
                h = V[(marks & -marks).bit_length()-1]
                first = (B.tolist(),h.tolist())
    t = sum(n%3 != 0 for n in m)
    admissible = 3**(16-t*t)*math.prod(3**t-3**k for k in range(t))
    print(dict(m=m,D=D,admissible_B=admissible,B_without_unmarked=base,
               marked_candidates_after_cheap=cheap_count,
               parameters_without_witness=missing,first=first),flush=True)

for m in types:
    if sum(m) == 10:
        search(m)
```
