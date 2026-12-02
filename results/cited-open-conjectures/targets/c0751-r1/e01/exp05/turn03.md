```python
from itertools import product
from collections import Counter

# Independent k=10 check: enumerate all ordered orthogonal-pair states
# with the required odd/even asymmetry parities. Use signed dot-product
# collisions directly, without SAT or the singleton/doubleton reduction.
k = 10
B = (1 << k) - 1
masks = [m for m in range(B + 1) if m.bit_count() >= k - 3]
odd = [(F,I) for F,I in product(masks, repeat=2) if (F^I).bit_count() % 2]
even = [(J,K) for J,K in product(masks, repeat=2) if not (J^K).bit_count() % 2]
all_states = (1 << len(even)) - 1

def characters(side):
    # Bit j says whether the j-th state's selected sign has odd
    # intersection with a given exponent mask.
    bits = []
    for t in range(k):
        raw = bytearray((len(even)+7)//8)
        for j,p in enumerate(even):
            if (p[side] >> t) & 1:
                raw[j//8] |= 1 << (j%8)
        bits.append(int.from_bytes(raw, 'little'))
    table = [0]
    for v in bits:
        table += [x^v for x in table]
    return table

CJ, CK = characters(0), characters(1)
def shift(m,s):
    return ((m << s) & B) if s >= 0 else m >> -s
def passing(F,I,s):
    f,i = shift(F,s), shift(I,s)
    return all_states ^ ((CJ[f]^CK[i]) | (CK[f]^CJ[i]))

# Verify the collision predicates against distinct projected levels on
# the four signed rays, for both signs of the normal and exponent shift.
for F,I in odd[::1109]:
    for j in range(0,len(even),2333):
        J,K = even[j]
        baseline = sum(m.bit_count() for m in (F,I,J,K))
        for s in (-9,-3,-2,2,3,9):
            a,b = 1 << max(s,0), 1 << max(-s,0)
            good = True
            for sign in (-1,1):
                levels = {v << t for m,v in ((F,a),(I,-a),(J,sign*b),(K,-sign*b))
                          for t in range(k) if (m>>t)&1}
                good &= (baseline-len(levels))%2 == 0
            assert good == bool(passing(F,I,s) & (1<<j))

print("odd-line states, even-line states, ordered pairs:",len(odd),len(even),len(odd)*len(even))
for order in [list(range(2,k)),list(range(k-1,1,-1))]:
    totals = [0]*len(order)
    for F,I in odd:
        live = all_states
        for n,s in enumerate(order):
            live &= passing(F,I,s) & passing(F,I,-s)
            totals[n] += live.bit_count()
            if not live:
                break
    print("cumulative survivors (absolute shift, count):",list(zip(order,totals)),flush=True)
```
