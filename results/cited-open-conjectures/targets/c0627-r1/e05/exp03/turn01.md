```python
from itertools import product
from functools import lru_cache
from math import comb, prod

Q = 16
P = range(Q)
stride = 128  # no length (forward or reversed) spans two boundary slots

def choices(s):
    for a, b, m in product(P, P, range(2)):
        n = a + b + 2*m
        yield n % Q, (-s*n-b-m) % Q, a+b+m, (a,b,m), comb(15,a)*comb(15,b)

links = [list(choices(s)) for s in P]
def columns(s, reverse):
    cols = [set() for _ in P]
    for i,j,t,_,_ in links[s]:
        if reverse:
            cols[i].add((j,31-t))
        else:
            cols[j].add((i,t))
    return cols

fwd = [columns(s,False) for s in P]
rev = [columns(s,True) for s in P]
identity = [1 << (i*stride) for i in P]
def step(v, cols):
    out = []
    for edges in cols:
        bits = 0
        for i,t in edges:
            bits |= v[i] << t
        out.append(bits)
    return out

def pack(v):
    return sum(x << (j*Q*stride) for j,x in enumerate(v))

first = [step(identity,M) for M in fwd]
last = [step(identity,M) for M in rev]
prefix = [(a,b,pack(step(first[a],fwd[b]))) for a,b in product(P,repeat=2)]
# Suffix lengths are encoded as 93 minus their actual length.
bank = [(a,b,x << 13,x << 44) for a,b,x in prefix]
reverse_two = {(d,e):step(last[e],rev[d]) for d,e in product(P,repeat=2)}

missing80 = []
missing49 = 0
least = None
scanned = 0
for c,d,e in product(P,repeat=3):
    suffix = pack(step(reverse_two[d,e],rev[c]))
    for a,b,p80,p49 in bank:
        overlap = (p80 & suffix).bit_count()
        if not overlap:
            missing80.append((a,b,c,d,e))
        if not (p49 & suffix):
            missing49 += 1
        if least is None or overlap < least[0]:
            least = (overlap,(a,b,c,d,e))
        scanned += 1

print("five-cycle labeled words, 80 misses, 49 misses:", scanned,len(missing80),missing49)
print("first misses:",missing80[:10], "minimum matched (two-link length,start,end) slots:",least)

# Independent indexed transfer for the least-overlap word.
word = least[1]
def indexed_degrees(word):
    width = 160  # every coefficient is <= 2^155
    trace = 0
    for start in P:
        state = [int(i == start) for i in P]
        for s in word:
            out = [0]*Q
            for i,j,t,_,w in links[s]:
                out[j] += (state[i]*w) << (width*t)
            state = out
        trace += state[start]
    return tuple((trace >> (width*t)) % (1 << width) for t in (49,80))

def witness(word, goal):
    for start in P:
        @lru_cache(None)
        def walk(k,i,remaining):
            if k == 5:
                return () if i == start and remaining == 0 else None
            for ii,j,t,profile,_ in links[word[k]]:
                if ii != i or not 0 <= remaining-t <= 31*(4-k):
                    continue
                if k == 4 and not 0 < t < 31:
                    continue
                tail = walk(k+1,j,remaining-t)
                if tail is not None:
                    return (profile,) + tail
            return None
        result = walk(0,start,goal)
        if result is not None:
            return result

print("word and exact indexed (N49,N80):",word,indexed_degrees(word))
w = witness(word,80)
if w is not None:
    sums = [0]*5
    for i,(s,(a,b,m)) in enumerate(zip(word,w)):
        n = a+b+2*m
        sums[i] += n
        sums[(i+1)%5] += s*n+b+m
    assert sum(map(sum,w)) == 80 and all(x%16 == 0 for x in sums)
    print("80-profile, ordinary sums, indexed contribution:",w,sums,
          prod(comb(15,a)*comb(15,b) for a,b,m in w))
```

