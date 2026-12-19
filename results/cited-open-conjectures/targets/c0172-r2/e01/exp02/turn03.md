```python
from itertools import product
from functools import lru_cache

# Try to certify ALL two-ring word lengths, not just another finite cutoff.
# Anchor at any two consecutive bare cells. Around their common rung fix
# (P,A) = (1,3), (2,0), (3,1), respectively. H=0 now sees three colors.
# Strengthen the remaining problem: P stays in {1,2,3} and consecutive P's
# differ; at a bare-bare junction do not use either optional diagonal.
R = list(product((1,2,3), range(4)))
N = len(R)
L,M,D = map(R.index, ((1,3),(2,0),(3,1)))
letters = "X><="  # bare, right unit guard, left unit guard, either even guard
# A unit guard also suffices for any odd guard (extend by backtracking).
# An even guard needs proper square sides and at least one equal diagonal.
def cell(j,k,g):
    p,a = R[j]
    q,b = R[k]
    if p == q:
        return False
    if g == "X":
        return True
    if a == b or a == p or b == q:
        return False
    if g == ">":
        return a != q
    if g == "<":
        return p != b
    return a == q or p == b

def retire(i,j,k):
    p,a = R[i]
    q,b = R[j]
    s,d = R[k]
    return len({0,p,s,b}) >= 3 and len({q,a,d}) >= 3

assert cell(L,M,"X") and cell(M,D,"X") and retire(L,M,D)
def bit(j,k):
    return 1 << (N*j+k)

steps = {}
cap = {}
for prevbare in (False,True):
    cap[prevbare] = sum(bit(i,L) for i in range(N)
                        if not prevbare or retire(i,L,M))
    for g in letters:
        steps[prevbare,g] = [
            sum(bit(j,k) for k in range(N) if cell(j,k,g)
                and (not (prevbare and g=="X") or retire(i,j,k)))
            for i,j in product(range(N), repeat=2)]

@lru_cache(None)
def image(S,prevbare,g):
    rows = steps[prevbare,g]
    ans = 0
    while S:
        b = S & -S
        ans |= rows[b.bit_length()-1]
        S ^= b
    return ans

# Superset pruning is exact for this universal-existence question:
# every retained set is attained, and under every future suffix its image
# is contained in the image of each discarded superset it dominates.
def minimal(sets):
    keep = []
    for s in sorted(sets,key=lambda x:(x.bit_count(),x)):
        if not any((t & s)==t for t in keep):
            keep.append(s)
    return tuple(sorted(keep))

family = ((),(bit(M,D),))
seen = {}
results = []
for m in range(41):
    if family in seen:
        print("EXACT RECURRENCE: tail length",m,"equals",seen[family],
              "; circumference = tail length + 2")
        break
    seen[family] = m
    bad = [sum(not (s & cap[bool(f)]) for s in sets)
           for f,sets in enumerate(family)]
    results.append(not any(bad))
    print("tail",m,"minimal-set counts",tuple(map(len,family)),
          "nonclosing minima",bad,flush=True)
    nxt = [set(),set()]
    for f,sets in enumerate(family):
        for s in sets:
            for g in letters:
                nxt[g=="X"].add(image(s,bool(f),g))
    family = tuple(minimal(z) for z in nxt)
else:
    print("no recurrence certified in cutoff")
if family in seen and m > seen[family] and all(results[seen[family]:]):
    print("all circumferences >=",3+max((i for i,v in enumerate(results) if not v),
                                        default=-1),"certified by the fixed anchor")
```
