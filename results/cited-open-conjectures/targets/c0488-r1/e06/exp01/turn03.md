```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter

# Independent tuple implementation. Start with just the elementary rules;
# add stronger necessary conditions only if a violating vector remains.
def pad(x):
    return tuple(x) + (0,)*(9-len(x))
zero = pad(())
types = [(v,q) for v in range(5) for q in range(min(v,2)+1)]
M = (4,0)
U = {}
s = {}
for v,q in types:
    box = list(product(*([range(2)]*q + [range(3)]*(v-q))))
    U[v,q] = tuple(sum(sum(b)==i for b in box) for i in range(9))
    s[v,q] = max(map(sum,box))

@cache
def mac(x,i):
    if not x:
        return 0
    k = i
    while comb(k+1,i)<=x:
        k += 1
    return comb(k+1,i+1) + (mac(x-comb(k,i),i-1) if i>1 else 0)

def adjacent(T,i,x,y):
    if i==0:
        return y<=T[0]*x
    return y <= mac(x,i) - int(x>0 and i >= (1 if T[0]==T[1] else 2))

@cache
def link(T,a):
    return pad([U[T][i]-a[s[T]-i] for i in range(s[T]+1)])

S = {}
for T in types:
    u = U[T]; j = s[T]
    def extend(h):
        if len(h)==j+1:
            yield pad(h)
            return
        i = len(h)-1
        for y in range(u[i+1]+1):
            if (adjacent(T,i,h[-1],y)
                and adjacent(T,j-i-1,u[i+1]-y,u[i]-h[-1])):
                yield from extend(h+[y])
    S[T] = {a for h0 in (0,1) for a in extend([h0])}
    assert all(link(T,a) in S[T] for a in S[T])

omega = sorted((p for p in product(range(4),repeat=5)
                if sum(p)==3 and 3 not in p[1:4]),reverse=True)
H = [sum(x*3**(3-i) for i,x in enumerate(p[:4])) for p in omega]
target = [81-x for x in H]
grid = []
for k in range(32):
    cells = [b for b in product(range(3),repeat=4)
             if sum(x*3**(3-i) for i,x in enumerate(b))<H[k]]
    z = tuple(sum(sum(b)==i for b in cells) for i in range(9))
    a = link(M,z)
    assert (sum(a),sum(a[5:]))==(target[k],k)
    grid.append(a)

def le(a,b):
    return all(x<=y for x,y in zip(a,b))

# All decompositions a=b+z^d c with b in the first type and c in
# the second. Use genuinely componentwise subtraction, not packed digits.
def decomp(a,B,C,d):
    for b in B:
        if b[:d]!=a[:d]:
            continue
        c = pad([x-y for x,y in zip(a[d:],b[d:])])
        if c in C and le(c,a):
            yield b,c

def round_once(S,level):
    @cache
    def double(a,v,q):
        V = S[v-1,q-1]
        pairs = list(decomp(a,V,V,1))
        return any(le(c,e) and le(g,b) for b,c in pairs for e,g in pairs)

    @cache
    def cub(a,v,k,three):
        B,E = S[v-1,k], S[v,k+1]
        left = [(b,c) for b,c in decomp(a,B,E,1)
                if not three or double(c,v,1)]
        if not left:
            return False
        for g in B:
            if not le(g,a) or any(g[-2:]):
                continue
            e = tuple(x-y for x,y in zip(a,(0,0)+g[:-2]))
            if e in E and (not three or double(e,v,1)):
                if any(le(c,e) and le(g,b) for b,c in left):
                    return True
        return False

    @cache
    def common(a,v,p):
        if p>v:
            return False
        return any(True for _ in decomp(a,S[v-1,0],S[v-p,0],1))

    @cache
    def generic(a,v,q):
        pairs = list(decomp(a,S[v-1,max(0,q-1)],S[v,q],1))
        if not any(b in S[v-1,min(v-1,q)] and b[1]==v-1 and
                   all(v*x>=y for x,y in zip(c,a[1:])) for b,c in pairs):
            return False
        for i in range(1,8):
            for k in range(min(a[i],a[i+1])):
                if (a[i]-k)*(a[i+1]-k)<=v-1:
                    if not any(b[1]==v-1 and c[i]<=k for b,c in pairs):
                        return False
                    break
        return True

    def keep(T,a):
        if a==zero:
            return True
        v,q = T; w = a[1]; p = comb(w+1,2)-a[2]
        q0 = max(0,q+w-v,int(p>0))
        if a not in S[w,q0] or (q and a not in S[v,q-1]):
            return False
        if level>=3:
            j = max(i for i,x in enumerate(a) if x)
            if a[:j]+(a[j]-1,)+a[j+1:] not in S[T]:
                return False
        if not level or w<v or v<2:
            return True
        if p>=2 and a not in S[v,2] and not common(a,v,p):
            return False
        if level>=4 and not generic(a,v,q):
            return False
        if q:
            if double(a,v,q):
                return True
            if a[2]<=2*(v-1):
                return False
            if level>=2 and a[3] <= (v-1)+comb(v+1,2)-2:
                return cub(a,v,1,False)
        elif a[3] <= (v-1)+comb(v+1,2)-1 or p:
            return cub(a,v,0,level>=2 and a[3]<=3*(v-1))
        return True

    D = {}
    for T,V in S.items():
        P = {a for a in V if keep(T,a)}
        D[T] = {a for a in P if link(T,a) in P}
    return D

for level,name in enumerate(("essential types", "two-factor splits",
                             "three factors and irreducible quadric splits",
                             "top socle deletion", "linear rank bounds")):
    losses = []
    while True:
        D = round_once(S,level)
        loss = sum(len(S[T])-len(D[T]) for T in types)
        S = D
        assert all(a in S[M] for a in grid)
        losses.append(loss)
        if not loss:
            break
    bad = [a for a in S[M] if sum(a)<target[sum(a[5:])]]
    focus = [a for a in S[M] if sum(a)==41 and sum(a[5:])>=6]
    print(name, "round losses",losses,"main",len(S[M]),"focus",len(focus),
          "violations",sorted(Counter(sum(a[5:]) for a in bad).items()),flush=True)
    if not bad:
        break
print("final type counts",[(T,len(S[T])) for T in types])
print("minima",[min(sum(a) for a in S[M] if sum(a[5:])==k) for k in range(32)])
print("remaining below threshold",sorted((sum(a[5:]),sum(a),a) for a in bad))
```
