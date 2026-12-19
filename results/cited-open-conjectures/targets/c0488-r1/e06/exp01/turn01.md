```python
from itertools import product
from math import comb
from functools import cache
from collections import Counter

def pack(h):
    return int.from_bytes(bytes(h), "little")

def vec(a):
    return tuple(a.to_bytes(9, "little"))

def length(a):
    return sum(vec(a))

def tail(a):
    return sum(vec(a)[5:])

guard = pack([128] * 9)
def le(a, b):
    return ((guard + b - a) & guard) == guard

@cache
def growth(n, i):
    ans = 0
    for j in range(i, 0, -1):
        if not n:
            break
        k = j
        while comb(k + 1, j) <= n:
            k += 1
        n -= comb(k, j)
        ans += comb(k + 1, j + 1)
    return ans

# Type (v,q) means v variables, q quadrics and v-q cubics.
types = [(v,q) for v in range(5) for q in range(min(v,2)+1)]
U = {}
raw = {}
for v,q in types:
    u = [1]
    for d in [2]*q + [3]*(v-q):
        w = [0]*(len(u)+d-1)
        for i,x in enumerate(u):
            for j in range(d):
                w[i+j] += x
        u = w
    U[v,q] = tuple(u)
    out = {0}
    def gen(i, prev, a):
        if i == len(u):
            out.add(a)
            return
        hi = u[i]
        if i >= 2:
            hi = min(hi, growth(prev,i-1) - int(i>=3 and prev>0))
        for x in range(hi+1):
            gen(i+1, x, a + (x << (8*i)))
    gen(1,1,1)
    raw[v,q] = out

UC = {T:pack(u) for T,u in U.items()}
def link(a,T):
    return UC[T] - int.from_bytes(a.to_bytes(len(U[T]),"little"),"big")

def refine(D):
    E = {}
    for T,S in D.items():
        out = set()
        for a in S:
            if link(a,T) not in S:
                continue
            v = (a>>8)&255
            if a not in D[v,0]:
                continue
            if ((a>>16)&255) < comb(v+1,2) and a not in D[v,1]:
                continue
            out.add(a)
        E[T] = out
    return E

D = raw
for _ in range(3):
    D = refine(D)

T = (4,0)
B = sorted(D[3,0])
E = D[4,1]
def pairs(a):
    left, right = [], []
    for b in B:
        c, rem = divmod(a-b,256)
        if rem == 0 and c in E:
            left.append((b,c))
        e = a-(b<<16)
        if e in E:
            right.append((e,b))
    return left,right

def splitcounts(a):
    left,right = pairs(a)
    k=l=ko=lo=0
    for b,c in left:
        for e,g in right:
            if le(g,b):
                k += 1
                ko += le(c,a) and le(g,a)
                if le(c,e):
                    l += 1
                    lo += le(c,a) and le(g,a)
    return k,l,ko,lo

control = sorted((a for a in D[T] if length(a)==35 and tail(a)>=5),key=vec)
print("control (a2,a3,a4,a5); counts g<=b, both; same with c,g<=a")
for a in control:
    print(vec(a)[2:6], splitcounts(a), "outside middle:",vec(a)[:2]+vec(a)[6:])

@cache
def splitok(a):
    h = vec(a)
    # P(I_3) meets the 12-dimensional linear-times-quadric variety;
    # if I already contains a quadric, a product exists regardless.
    if h[3]>12 and h[2]==10:
        return True
    left,right = pairs(a)
    return any(le(c,e) and le(g,b) for b,c in left for e,g in right)

@cache
def quadok(a):
    h = vec(a)
    v = h[1]
    q = comb(v+1,2)-h[2]
    if q<2 or a in D[v,2]:
        return True
    # Without a coprime pair all quadrics share L, so I:L contains
    # q independent linear forms in the essential polynomial ring.
    if q>v:
        return False
    return any(a-(c<<8) in D[v-1,0] and le(c,a) for c in D[v-q,0])

omega = sorted((p for p in product(range(4),repeat=5)
                if sum(p)==3 and 3 not in p[1:4]), reverse=True)
H = [sum(x*3**(3-i) for i,x in enumerate(p[:4])) for p in omega]
target = [81-x for x in H]
assert len(target)==32 and target[6]==42 and U[T]==(1,4,10,16,19,16,10,4,1)

def stage(a):
    if not splitok(a):
        return 0
    if not quadok(a):
        return 1
    z = link(a,T)
    if not splitok(z):
        return 2
    if not quadok(z):
        return 3
    return 4

focus = sorted((a for a in D[T] if length(a)==41 and tail(a)>=6),key=vec)
fc = Counter((tail(a),stage(a)) for a in focus)
print("length 41, t>=6: counts by (t,last stage), where 4 passes everything:",sorted(fc.items()))
print("length 41 final vectors:",[vec(a) for a in focus if stage(a)==4])

mins = [[82]*32 for _ in range(5)]
witness = [None]*32
viol = Counter()
for a in D[T]:
    t,n = tail(a),length(a)
    # An explicit grid attains target[t]; also check rather than assume
    # that at least one vector on that boundary passes every filter.
    if n>target[t]:
        continue
    j = stage(a)
    for i in range(j+1):
        mins[i][t] = min(mins[i][t],n)
    if j==4:
        if n<target[t]:
            viol[t] += 1
        if witness[t] is None or (n,vec(a)) < (length(witness[t]),vec(witness[t])):
            witness[t]=a

print("t order 0..31; threshold:",target)
for label,row in zip(("depth3","product","product+quadrics","also linked product","also linked quadrics"),mins):
    print(label,row)
print("violating vector counts after all filters:",sorted(viol.items()))
print("minimum-length numerical targets:",[(t,vec(witness[t])) for t in sorted(viol)])
```
