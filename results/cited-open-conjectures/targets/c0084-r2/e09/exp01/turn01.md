```python
from collections import Counter
from functools import cache
from itertools import combinations, product

abc = "abc"
def letters(s):
    return tuple(abc.index(c) for c in s)

# Right multiplication in the simple-root basis, with Cartan rows
# (2,-1,-2), (-2,2,-2), (-2,-1,2). All matrix entries are exact integers.
def mul(M, k):
    a,b,c,d,e,f,g,h,i = M
    if k == 0:
        return (-a,b+a,c+2*a, -d,e+d,f+2*d, -g,h+g,i+2*g)
    if k == 1:
        return (a+2*b,-b,c+2*b, d+2*e,-e,f+2*e, g+2*h,-h,i+2*h)
    return (a+2*c,b+c,-c, d+2*f,e+f,-f, g+2*i,h+i,-i)

identity = (1,0,0,0,1,0,0,0,1)
mat, index, word, R = [identity], {identity:0}, [()], [[-1]*3]
for u, M in enumerate(mat):
    if len(word[u]) == 14:
        break
    for k in range(3):
        if R[u][k] != -1:
            continue
        N = mul(M,k)
        v = index.get(N)
        if v is None:
            v = index[N] = len(mat)
            mat.append(N)
            word.append(word[u]+(k,))
            R.append([-1]*3)
        R[u][k], R[v][k] = v, u

length = list(map(len,word))
def val(s):
    u = 0
    for k in s:
        u = R[u][k]
        assert u != -1
    return u

def name(u):
    return "".join(abc[k] for k in word[u]) or "e"

def desc(u,k):
    v = R[u][k]
    return v != -1 and length[v] < length[u]

@cache
def spellings(u):
    if u == 0:
        return ((),)
    return tuple(p+(k,) for k in range(3) if desc(u,k)
                 for p in spellings(R[u][k]))

def le(u,v):
    for k in reversed(word[v]):
        if desc(u,k):
            u = R[u][k]
    return u == 0

def ideal(v):
    I = {0}
    for k in word[v]:
        I |= {R[u][k] for u in I}
    assert -1 not in I
    return I

# Each position of a reduced word contributes a downward left-reflection
# endpoint. Evaluate the deletion product even when it is not reduced.
down = []
for u,p in enumerate(word):
    D = {val(p[:j]+p[j+1:]) for j in range(len(p))}
    assert len(D) == length[u] and all(length[v] < length[u] for v in D)
    down.append(D)

def degrees(I):
    d = {u:length[u] for u in I}
    for u in I:
        for v in down[u]:
            d[v] += 1
    return d

x, w = val(letters("abacb")), val(letters("babcbabcbab"))
assert length[x] == 5 and length[w] == 11 and desc(x,1) and desc(w,1)
above_x = {u for u in range(len(word)) if le(x,u)}
up_x = {u for u,D in enumerate(down) if x in D}
assert up_x <= above_x
I0 = ideal(w)
d0 = degrees(I0)
N0 = down[x] | (up_x & I0)
P0 = {u for u in above_x & I0 if d0[u] > 11}
assert x in P0 and (len(I0),len(N0),d0[x]) == (230,12,12)
print("base spellings:", ["".join(abc[k] for k in p) for p in spellings(w)])
print("base |I|, d(x), positive vertices >=x:", len(I0), d0[x], len(P0))

for r in (1,2,3):
    L = 11+r
    tops = set()
    for p in spellings(w):
        for slots in combinations(range(L),r):
            it = iter(p)
            t = [None if j in slots else next(it) for j in range(L)]
            for ins in product(range(3),repeat=r):
                for j,k in zip(slots,ins):
                    t[j] = k
                v = val(t)
                if length[v] == L and desc(v,1):
                    tops.add(v)
    # Independent exhaustiveness check, not an insertion enumeration.
    assert tops == {v for v in range(len(word))
                    if length[v] == L and desc(v,1) and le(w,v)}

    mhist, classes, jumps, witness_origin = Counter(), Counter(), Counter(), Counter()
    examples = {}
    closest = None
    for v in sorted(tops):
        I = ideal(v)
        assert I0 <= I
        up = up_x & I
        new = up - I0
        m = len(new)
        mhist[m] += 1
        assert len(down[x])+len(up)-L == 1+m-r >= 0
        if closest is None or m < closest[0]:
            closest = (m,name(v),sorted(name(u) for u in new))
        if m != r-1:
            continue

        d = degrees(I)
        assert d[x] == L and min(d.values()) >= L
        pos = {u for u in above_x & I if d[u] > L}
        eligible = {u for u in up if desc(u,1)}
        det = eligible & pos
        kind = "witness-free" if not pos else "detected" if det else "COUNTEREXAMPLE"
        classes[kind] += 1
        if det:
            jumps[min(length[u]-length[x] for u in det)] += 1
        if pos:
            witness_origin[(bool(pos & P0),bool((pos & I0)-P0),bool(pos-I0))] += 1
        key = (len(det),-min((length[u]-length[x] for u in det),default=0),v)
        if kind not in examples or key < examples[kind][0]:
            z = min(pos,key=lambda u:(not desc(u,1),u in up,length[u],word[u])) if pos else None
            examples[kind] = (key,{
                "W":name(v), "|I_W|":len(I), "|[x,W]|":len(above_x & I),
                "d_W(x)":d[x], "new_endpoints":sorted(name(u) for u in new),
                "max_degree_on_[x,W]":max(d[u] for u in above_x & I),
                "z_(word,length,degree)":None if z is None else (name(z),length[z],d[z]),
                "all_eligible_(word,length,degree)":[(name(u),length[u],d[u])
                                                     for u in sorted(eligible)],
            })

    print("r =",r,"distinct eligible tops =",len(tops),"m:count =",dict(sorted(mhist.items())))
    print("minimum-m example (m,W,new endpoints):",closest)
    print("flat classifications:",dict(classes),"minimum detector jump:",dict(jumps))
    print("critical witness locations (old positive, old formerly flat, new):",
          dict(witness_origin))
    for kind,(_,example) in examples.items():
        print(kind,example)
```
