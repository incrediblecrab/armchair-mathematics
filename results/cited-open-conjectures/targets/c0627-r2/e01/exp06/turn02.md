```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import product
from math import comb, prod
from operator import xor

def frame_rank(F):
    piv = {}
    for x in F:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def carry(cols, r):
    # Each lane holds one integer coordinate; even lanes halve independently.
    w = (4*r+1).bit_length()
    low = (1 << w)-1
    parity = sum(1 << (i*w) for i in range(r+1))
    digits = [0]
    for g in cols:
        d = 1 + sum(((g >> i) & 1) << ((i+1)*w) for i in range(r))
        digits += [x+d for x in digits]
    groups = defaultdict(list)
    for d in set(digits):
        groups[d & parity].append(d)
    states = {j:j for j in range(r+1)}
    seen = {frozenset(states.items()):0}
    history = []
    n = 0
    while True:
        n += 1
        nxt = {}
        for c,j in states.items():
            for d in groups[c & parity]:
                z = (c+d) >> 1
                if j < nxt.get(z, r+1):
                    nxt[z] = j
        states = nxt
        best = min((j for c,j in states.items() if (c & low) == r), default=None)
        history.append((len(states), best))
        if best is None:
            return ('MISS', n), history
        if best == 0:
            return ('scale', n), history
        sig = frozenset(states.items())
        if sig in seen:
            return ('cycle', seen[sig], n), history
        seen[sig] = n

def direct(F,r,q):
    # Enumerate second-frame multiplicities. The identity-frame ones are forced.
    total = 0
    witness = None
    for y in product(range(q), repeat=r):
        x = tuple(-sum(v*((g >> i)&1) for v,g in zip(y,F)) % q for i in range(r))
        j = r*q-sum(x)-sum(y)
        if 0 <= j <= r:
            total += comb(r,j)*prod(comb(q-1,v) for v in x+y)
            if witness is None or j < witness[0]:
                witness = (j,x+y)
    return total, witness

for r in (4,5):
    I = tuple(1 << i for i in range(r))
    options = []
    for i in range(r):
        allowed = [1 << t for t in range(max(0,i-1), min(r,i+2))]
        options.append([sum(v*b for v,b in zip(allowed,bits))
                        for bits in product(range(2),repeat=len(allowed))])
    outcomes, basis_outcomes, profiles = Counter(), Counter(), Counter()
    examples = {}
    for F in product(*options):
        cols = I+F
        outcome, hist = carry(cols,r)
        outcomes[outcome] += 1
        if frame_rank(F) == r:
            basis_outcomes[outcome] += 1
        profiles[tuple(j for _,j in hist)] += 1
        examples.setdefault(outcome,(F,hist))
        if outcome[0] == 'MISS':
            q = 1 << outcome[1]
            print('CANDIDATE r=k=',r,'q=',q,'I=',I,'F=',F,'layers=',hist,flush=True)
            if q**r <= 2000000:
                print('independent indexed count:',direct(F,r,q),flush=True)
            break
    print('r=',r,'number tested=',sum(outcomes.values()),'outcomes=',sorted(outcomes.items()),
          'invertible F over F2=',sorted(basis_outcomes.items()),flush=True)
    print('minimum-padding profiles=',sorted(profiles.items(),key=str),flush=True)
    for o,(F,h) in sorted(examples.items()):
        if o[0] != 'scale' or o[1] > 2:
            print('exceptional example',o,'F=',F,'layers=',h,
                  'independent (indexed count, minimum-padding witness) q=4:',direct(F,r,4),flush=True)
    if any(o[0]=='MISS' for o in outcomes):
        break
```
