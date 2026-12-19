```python
from itertools import product
from math import comb
from collections import Counter, defaultdict

n = 8282
m = n - 3

def diff(v, d):
    for _ in range(d):
        v = tuple(y-x for x, y in zip(v, v[1:]))
    return v

B = [v for v in product((-1, 0, 1), repeat=10) if not any(diff(v, 6))]
print("D_8273 words:", B)
assert all(len(set(v)) == 1 for v in B)

known = set(range(10)) | set(range(8273, 8283)) | set(range(4138, 4145))
states = []
for b in (v[0] for v in B):
    for A in product((0, 1), repeat=10):
        R = tuple(x+b for x in A)
        if not set(R) <= {0, 1}:
            continue
        if len({(A[i]+R[i+5]) % 2 for i in range(5)}) != 1:
            continue
        ends = tuple(A[i]+R[i+3] for i in range(7))
        if any(x % 2 for x in diff(ends, 3)):
            continue
        for C in product((0, 1), repeat=7):
            if len({A[i]+R[i+5]-2*C[i+1] for i in range(5)}) != 1:
                continue
            V = [tuple(e+6*c-4*z for z in range(3)) for e,c in zip(ends,C)]
            for s0,s1,s2 in product(*V[:3]):
                if all(s0+i*(s1-s0)+comb(i,2)*(s2-2*s1+s0) in V[i]
                       for i in range(3,7)):
                    break
            else:
                continue
            h = A[0] ^ A[1]
            assert all(x == (A[0] ^ (h*(i%2))) for i,x in enumerate(A))
            assert len(set(C)) == 1
            label = (A[0],h,b,C[0])
            mask = sum(x << (off+i) for off,v in [(0,A),(8273,R),(4138,C)]
                       for i,x in enumerate(v))
            states.append((label,mask))
print("exact projected seeds (A0,h,b,c):", sorted(lab for lab,_ in states))

def columns(p):
    a,r = divmod(m,p)
    cols = defaultdict(lambda: [0]*4)
    for j in range(a+1):
        for i in range(r+1):
            w = (-1)**(a-j+r-i)*comb(a,j)*comb(r,i)
            for u in range(4):
                k = j*p+i+u
                cols[k][u] = (cols[k][u]+w) % p
    return {k:tuple(v) for k,v in cols.items() if any(v)}

def sums(keys,cols,p):
    out = [((0,0,0,0),0)]
    for k in keys:
        v = cols[k]
        out += [(tuple((x+y)%p for x,y in zip(s,v)), mask|(1<<k)) for s,mask in out]
    return out

def join(p):
    global states
    cols = columns(p)
    new = sorted(cols.keys()-known)
    old = sorted(cols.keys()&known)
    mid = len(new)//2
    table = defaultdict(list)
    for s,mask in sums(new[:mid],cols,p):
        table[s].append(mask)
    other = sums(new[mid:],cols,p)
    after = []
    cache = {}
    for lab,mask in states:
        target = tuple(-sum(cols[k][u] for k in old if (mask>>k)&1) % p for u in range(4))
        if target not in cache:
            matches = []
            for s,y in other:
                want = tuple((x-z)%p for x,z in zip(target,s))
                matches.extend(y|x for x in table.get(want,()))
            cache[target] = matches
        after.extend((lab,mask|z) for z in cache[target])
    states = after
    known.update(new)
    print("prime",p,"new bits",len(new),"labeled match counts",
          sorted(Counter(lab for lab,_ in states).items()),flush=True)

for p in (8269,8263,4133,4129,4127,8243,8237):
    join(p)

def intervals(keys):
    runs = []
    for k in sorted(keys):
        if runs and runs[-1][1] == k-1:
            runs[-1][1] = k
        else:
            runs.append([k,k])
    return runs

print("labeled domain:",intervals(known))
deviations = Counter()
for (a,h,b,c),mask in states:
    def expected(k):
        if k < 2000: return a ^ (h*(k%2))
        if k > 6300: return (a ^ (h*((k-8273)%2))) + b
        return c
    bad = tuple(k for k in sorted(known) if ((mask>>k)&1) != expected(k))
    deviations[len(bad)] += 1
    if bad and deviations[len(bad)] <= 2:
        print("exception",(a,h,b,c),bad)
print("histogram of deviations:",sorted(deviations.items()))

# Find a reproducible low-width order for subsequent one- and two-stride joins.
from sympy import primerange
def support(p):
    a,r = divmod(m,p)
    return {j*p+i for j in range(a+1) for i in range(r+4)}
dom = known.copy()
ps = {int(p):support(int(p)) for p in primerange(2900,8280)
      if m//p in (1,2) and (p<4127 or 4140<p<8237)}
schedule = []
while ps and not set(range(2900,5383)) <= dom:
    p = min(ps,key=lambda p:(len(ps[p]-dom),-p))
    width = len(ps[p]-dom)
    dom |= ps.pop(p)
    if width:
        schedule.append((p,width))
print("schedule length",len(schedule),"first 25",schedule[:25])
print("widths above 34",[(p,w) for p,w in schedule if w>34])
print("final domain",intervals(dom))
```
