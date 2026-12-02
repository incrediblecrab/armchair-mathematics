```python
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic

# Can a decorated triangle or K2,3 inside a large core be replaced by one
# cubic junction with three decorated arms? Test the entire three-terminal
# interface: all terminal colors, three separate capacities, and exact D.
def symmetric(x, y):
    flip = lambda q: tuple((a,b,-z) for a,b,z in q)
    return (tuple(x), tuple(y), flip(y), flip(x))

T = (
    symmetric([(1,1,0)], [(0,0,0)]),
    symmetric([(0,0,0)], [(0,1,0),(1,0,0)]),
    symmetric([(0,0,0),(0,0,1)], [(0,1,1),(1,0,-1)]),
    symmetric([(0,0,1),(1,1,-1)], [(0,0,0),(0,1,1),(1,0,-1)]),
)
names = ".ABc"
words = list(product(range(4), repeat=3))
wordname = lambda w: "".join(names[i] for i in w)
stride, offset = 32, 16
block = 4*8*stride
mask = (1<<block)-1

def shift(x,j):
    return x<<j if j>=0 else x>>(-j)

# Pack (external colors, allowed external usage, j) where internal
# D=2*j-1. Global color reversal allows terminal 0 to be fixed white.
@lru_cache(None)
def ext(x, occupied, word, common):
    ans = 0
    for ec in (0,2,4,6):
        choices = [T[w][2*((ec>>i)&1)+((x>>i)&1)] for i,w in enumerate(word)]
        for opts in product(*choices):
            internal = sum(b<<i for i,(a,b,z) in enumerate(opts))
            if internal&occupied or (common and internal.bit_count()>1):
                continue
            used = sum(a<<i for i,(a,b,z) in enumerate(opts))
            z = sum(v for a,b,v in opts)
            for cap in range(8):
                if not used&~cap:
                    ans |= 1<<(((ec//2)*8+cap)*stride+offset+z)
    return ans

stars = {}
for w in words:
    t = ext(0,0,w,True) | shift(ext(7,0,w,True),1)
    stars.setdefault(t,wordname(w))
# Discard easier stars as demands, but retain all distinct ones for an
# independent check of the minimal-basis coverage calculation.
hard = {t:w for t,w in stars.items()
        if not any(h!=t and h&~t==0 for h in stars)}
print("distinct decorated-star tables",len(stars),"minimal demands",len(hard),
      "representatives",list(hard.values()),flush=True)

@lru_cache(None)
def bank(x,occupied,j):
    if j:
        return shift(bank(x,occupied,0),j)
    return sum(ext(x,occupied,w,False)<<(k*block) for k,w in enumerate(words))

def interior(n, edges, pins, digits):
    states = set()
    for x in range(1<<n):
        dp = {(0,x.bit_count()-n//2)}
        for (u,v),d in zip(edges,digits):
            opts = T[d][2*((x>>u)&1)+((x>>v)&1)]
            dp = {(used|use,j+k) for used,j in dp for a,b,k in opts
                  for use in [(a<<u)|(b<<v)] if not used&use}
            if not dp:
                break
        pc = sum(((x>>v)&1)<<i for i,v in enumerate(pins))
        for used,j in dp:
            occ = sum(((used>>v)&1)<<i for i,v in enumerate(pins))
            states.add((pc,occ,j))
    return [(x,o,j) for x,o,j in states if not any(
        (x,h,j) in states for h in range(o) if h&~o==0)]

def decode(t):
    return [[tuple(2*j-1 for j in range(-15,16)
                   if t >> ((c*8+cap)*stride+offset+j)&1)
             for cap in (0,1,2,4,7)] for c in range(4)]

def analyze(label,n,edges,pins):
    start = monotonic()
    miss = Counter()
    reps = {}
    basis = {}
    covered = 0
    hardest = Counter()
    for k,digits in enumerate(product(range(4),repeat=len(edges))):
        packed = 0
        for x,o,j in interior(n,edges,pins,digits):
            assert -12 <= j <= 12
            packed |= bank(x,o,j)
        for out in words:
            t = packed&mask
            packed >>= block
            sims = [w for h,w in hard.items() if not h&~t]
            if k%251==0:
                assert bool(sims)==any(not h&~t for h in stars)
            if sims:
                covered += 1
                if len(sims)==1:
                    hardest[sims[0]] += 1
                continue
            miss[t] += 1
            if t not in reps:
                reps[t] = wordname(digits),wordname(out)
            if not any(not h&~t for h in basis):
                for h in [h for h in basis if not t&~h]:
                    del basis[h]
                basis[t] = reps[t]
        assert not packed
    total = 4**(len(edges)+3)
    assert covered+sum(miss.values())==total
    print(label,"layouts",total,"simulate a decorated star",covered,
          "no star",sum(miss.values()),"distinct uncovered tables",len(miss),
          "minimal uncovered tables",len(basis),"only-one-star counts",dict(hardest),
          "seconds",round(monotonic()-start,1),flush=True)
    for t,w in list(basis.items())[:8]:
        print("uncovered representative",label,"internal/arm words",w,
              "table frequency",miss[t],"D rows by colors 000,010,001,011;",
              "capacities 0,1,2,4,7:",decode(t),flush=True)

analyze("triangle",3,[(0,1),(1,2),(2,0)],(0,1,2))
analyze("K2,3",5,[(u,v) for u in (3,4) for v in (0,1,2)],(0,1,2))
```
