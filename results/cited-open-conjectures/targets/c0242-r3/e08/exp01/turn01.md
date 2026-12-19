```python
from itertools import product
from math import comb
from collections import Counter, defaultdict

n = 8276
p, q = 4133, 4129
starts = (0, q, 2*q)
layers = [s+i for s in starts for i in range(19)]
idx = {k:i for i,k in enumerate(layers)}
assert len(idx) == 57

def diffs(v, r):
    for _ in range(r):
        v = tuple(b-a for a,b in zip(v,v[1:]))
    return v

Bs = [b for b in product((-1,0,1), repeat=8) if not any(diffs(b,4))]
print("bounded B satisfying four rows:", Bs)

# Each prefix has at most one extension since the difference row is monic.
cs = [(-1)**(7-i)*comb(7,i) for i in range(7)]
As = []
for pre in product(range(-2,3), repeat=7):
    a = list(pre)
    for t in range(4):
        y = -sum(c*x for c,x in zip(cs,a[t:]))
        if abs(y)>2:
            break
        a.append(y)
    else:
        As.append(a)
print("bounded A words:", len(As))

cols = []
for s,factor in zip(starts,(1,-2,1)):
    for i in range(19):
        cols.append(tuple(factor*(-1)**(15-(i-t))*comb(15,i-t)
                          if 0<=i-t<=15 else 0 for t in range(4)))
fixed = {idx[b+i] for b in (0,p,2*p) for i in range(11)}
free = sorted(set(range(57))-fixed)
def subrows(indices):
    sums = [((0,0,0,0),0)]
    for i in indices:
        v = cols[i]
        sums += [(tuple((x+y)%q for x,y in zip(row,v)), mask|(1<<i))
                 for row,mask in sums]
    return sums
left = defaultdict(list)
for row,mask in subrows(free[:12]):
    left[row].append(mask)
right = subrows(free[12:])
all_solutions = []
for w in product((0,1), repeat=4):
    if w[0]:  # every omitted word is the complement of exactly one tested word
        continue
    bound = {b+t:w[t%4] for b in (0,8269) for t in range(8)}
    lifts = joins = 0
    for a in As:
        mask = 0
        for t,y in enumerate(a):
            ks = (t,p+t,2*p+t)
            opts = [bits for bits in product((0,1),repeat=3)
                    if bits[0]-2*bits[1]+bits[2] == y
                    and all(k not in bound or bound[k]==x for k,x in zip(ks,bits))]
            assert len(opts)<=1
            if not opts:
                break
            mask |= sum(x<<idx[k] for k,x in zip(ks,opts[0]))
        else:
            lifts += 1
            target = tuple(-sum(col[t] for i,col in enumerate(cols) if mask>>i&1)
                           for t in range(4))
            for row,rm in right:
                need = tuple((x-y)%q for x,y in zip(target,row))
                for lm in left.get(need,()):
                    m = mask|lm|rm
                    assert all(sum(col[t] for i,col in enumerate(cols) if m>>i&1)%q==0
                               for t in range(4))
                    all_solutions.append(m)
                    joins += 1
    print("word, Boolean lifts, joined masks:", ''.join(map(str,w)), lifts, joins)
print("normalized joins:",len(all_solutions))
if len(all_solutions)<=128:
    print("57-bit masks, low bit = first layer:", [hex(m) for m in all_solutions])
```

