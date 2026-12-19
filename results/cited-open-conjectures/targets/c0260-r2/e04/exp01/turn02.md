```python
from itertools import combinations, permutations, product
from collections import Counter, deque
from functools import lru_cache

E = [(0,1),(0,5),(1,2),(1,6),(2,7),(3,5),(3,6),(4,6),(4,7),(5,7)]
P = (0,2,3,4)
ES = set(E)
def adjacent(u,v):
    return tuple(sorted((u,v))) in ES
def meet(e,f):
    return any(u == v for u in e for v in f)
def near(e,f):
    return meet(e,f) or any(adjacent(u,v) for u in e for v in f)

# In this fragment no two pendants conflict with each other, even if strong.
assert not any(adjacent(u,v) for u,v in combinations(P,2))
inc = [[i for i,e in enumerate(E) if u in e] for u in P]
close = [[i for i,e in enumerate(E) if u in e or any(adjacent(u,v) for v in e)] for u in P]
previous = [[(j,meet(E[i],E[j])) for j in range(i) if near(E[i],E[j])] for i in range(len(E))]
col = []
full = set()
zero = {}
internal_count = total = 0

def enumerate_states(i):
    global internal_count, total
    if i < len(E):
        ban = {col[j] for j,touch in previous[i] if touch or col[j] >= 2}
        for c in range(6):
            if c not in ban:
                col.append(c)
                enumerate_states(i+1)
                col.pop()
        return
    internal_count += 1
    choices, masks = [], []
    for I,J in zip(inc,close):
        forbidden = {col[j] for j in I} | {col[j] for j in J if col[j] >= 2}
        allowed = [c for c in range(6) if c not in forbidden]
        if not allowed:
            return
        mask = sum(1 << (col[j]-2) for j in I if col[j] >= 2)
        choices.append(allowed)
        masks.append(mask)
    if all(0 in cs for cs in choices):
        zero.setdefault(tuple(masks), tuple(col))
    options = [[(16*c+m) << (7*k) for c in cs] for k,(cs,m) in enumerate(zip(choices,masks))]
    for a,b,c,d in product(*options):
        full.add(a|b|c|d)
        total += 1

enumerate_states(0)
assert len(zero) == sum(all(((s>>(7*k))&127)<16 for k in range(4)) for s in full)
print('Exceptional fragment: internal colorings, pendant-extended colorings, distinct unrestricted boundary states, distinct all-0 states:',
      internal_count,total,len(full),len(zero),flush=True)
print('All-0 states by sorted boundary strong-set sizes:',
      sorted(Counter(tuple(sorted(m.bit_count() for m in r)) for r in zero).items()),flush=True)
del full

# The generic type G conservatively models ANY fragment with the earlier all-0,
# single two-color-palette witness. Use the WHOLE chosen palette at all ports:
# disjointness with these upper bounds suffices for all actual incident masks.
pairs = [m for m in range(16) if m.bit_count()==2]
Grows = [(m,m,m,m) for m in pairs]
states = list(product([m for m in range(1,16) if m.bit_count()<=2],repeat=2))
index = {p:i for i,p in enumerate(states)}
def transfer(rows,p):
    by_left = {}
    for r in rows:
        l = r[p[0]],r[p[1]]
        t = r[p[2]],r[p[3]]
        by_left[l] = by_left.get(l,0) | 1<<index[t]
    T = []
    for x,y in states:
        allowed = 0
        for (u,v),targets in by_left.items():
            if not (x&u or y&v):
                allowed |= targets
        T.append(allowed)
    return tuple(T)

mat = {'G':transfer(Grows,range(4))}
rep = {}
for p in permutations(range(4)):
    T = transfer(zero,p)
    if T not in rep:
        label = 'X'+str(len(rep))
        rep[T] = label
        mat[label] = T
        print(label,'frame:',tuple(P[j] for j in p),
              'has witness avoiding {2,3} on left and {4,5} on right:',
              next((''.join(map(str,cs)) for r,cs in zero.items()
                    if all(not r[j]&3 for j in p[:2]) and all(not r[j]&12 for j in p[2:])),None),flush=True)
print('Distinct all-0 exceptional transfer matrices over all 24 ordered frames:',len(rep),flush=True)

@lru_cache(maxsize=16384)
def extend_row(bits,label):
    answer = 0
    while bits:
        bit = bits & -bits
        answer |= mat[label][bit.bit_length()-1]
        bits ^= bit
    return answer
def append(M,label):
    return tuple(extend_row(bits,label) for bits in M)
def closed(M):
    return any((r>>i)&1 for i,r in enumerate(M))

for word in product(mat,repeat=3):
    M = append(append(mat[word[0]],word[1]),word[2])
    if not closed(M):
        print('Triangle inconclusive with upper bounds / all-0 slice:',word)
print('Triangle results above use only exact realizable exceptional states and conservative generic states.',flush=True)

# Exhaust the finite transfer semigroup if small. Track parity, presence of X,
# and whether length >=3. A missing diagonal is NOT an unrestricted failure.
I = tuple(1<<j for j in range(len(states)))
start = (I,0,False,0)
seen = {start}
q = deque([(start,())])
hist = Counter()
shortest = {}
while q and len(seen)<2500:
    (M,par,hasX,cap),word = q.popleft()
    if cap == 3:
        key = (par,hasX,closed(M))
        hist[key] += 1
        shortest.setdefault(key,word)
    for label in mat:
        dest = (append(M,label),1-par,hasX or label!='G',min(3,cap+1))
        if dest not in seen:
            seen.add(dest)
            q.append((dest,word+(label,)))
print('Semigroup exhausted:',not q,'augmented products discovered:',len(seen))
for k,count in sorted(hist.items()):
    print('(odd length, contains X, closed):',k,'distinct augmented products:',count,'shortest word:',shortest[k])
```
