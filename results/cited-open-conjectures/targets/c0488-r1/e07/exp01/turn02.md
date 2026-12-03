```python
from functools import cache
from itertools import product
from math import comb
from operator import sub

# Independent tuple-arithmetic audit, using simultaneous rather than in-place
# sweeps. Also separate the common-factor witness from the two-order LM test
# to see whether this accounts for the difference in survivor counts.
keys = [(v,q) for v in range(5) for q in range(min(v,2)+1)]
zero = (0,)*9
pad = lambda x: tuple(x) + (0,)*(9-len(x))
U = {}
for v,q in keys:
    box = list(product(*([range(2)]*q + [range(3)]*(v-q))))
    U[v,q] = tuple(sum(sum(x)==i for x in box) for i in range(2*v-q+1))

@cache
def grow(n,i):
    if not n:
        return 0
    j = i
    while comb(j+1,i) <= n:
        j += 1
    rest = n-comb(j,i)
    return comb(j+1,i+1) + (grow(rest,i-1) if rest else 0)

def dual(h,K):
    u = U[K]
    return pad(tuple(u[i]-h[len(u)-1-i] for i in range(len(u))))

def initial(K):
    v,q = K
    u = U[K]
    def fill(a):
        i = len(a)-1
        if len(a)==len(u):
            yield pad(a)
        else:
            bound = (v if i==0 else grow(a[-1],i)
                     - int(a[-1]>0 and i+1 >= (2 if v==q else 3)))
            for n in range(min(u[i+1],bound)+1):
                yield from fill(a+(n,))
    H = {zero, *fill((1,))}
    return {h for h in H if dual(h,K) in H}

E = {K:initial(K) for K in keys}

def basic(h,K,F):
    v,q = K
    w = h[1]
    if dual(h,K) not in F[K] or (q and h not in F[v,q-1]):
        return False
    if w<v:
        return h in F[w,max(0,q-v+w)]
    if v and not q and h[2]<comb(v+1,2):
        return h in F[v,1]
    return True

def fixed(F,predicate):
    hist = [len(F[4,0])]
    while True:
        T = {K:{h for h in F[K] if predicate(h,K,F)} for K in keys}
        hist.append(len(T[4,0]))
        if T==F:
            return T,hist
        F = T

core,hist = fixed(E,basic)
print("simultaneous basic sweeps",hist)
def control(F,L,k):
    return sum(sum(h)==L and sum(h[5:])>=k for h in F[4,0])
print("before product splits: L=41, tail>=6:",control(core,41,6),flush=True)

def le(a,b):
    return all(x<=y for x,y in zip(a,b))

@cache
def options(h,K,kind):
    v,q = K
    HK = (v-1,max(0,q-1))
    QK = (v,max(q,1))
    out = []
    if kind in ("LM","LQ"):
        # b = R/(I,L); c = R/(I:L) kills the other factor.
        for b in core[HK]:
            if b[0]!=1 or b[1]!=v-1:
                continue
            c = tuple(map(sub,h[1:],b[1:]))+(0,)
            if c in core[HK if kind=="LM" else QK] and le(c,h):
                out.append((b,c))
    else:
        # g = R/(I:Q) kills L; e = R/(I,Q). No discarded high digits.
        for g in core[HK]:
            assert g[7:]==(0,0)
            e = h[:2]+tuple(map(sub,h[2:],g[:7]))
            if e in core[QK] and le(g,h):
                out.append((e,g))
    return out

@cache
def fits(c,e):
    return le(c,e)

def product_test(h,K,F,mode):
    if not basic(h,K,F):
        return False
    v,q = K
    if not v or h[1]!=v or (q<min(2,v) and h in F[v,q+1]):
        return True
    HK, QK = (v-1,max(0,q-1)), (v,max(1,q))
    n2 = comb(v+1,2)
    p = n2-h[2]
    common = p>=2 and h not in F[v,2]  # p>=2 implies v>=2
    if common and p>v:
        return False
    if common or h[2]<=2*v-2:
        pairs = [(b,c) for b,c in options(h,K,"LM") if b in F[HK] and c in F[HK]]
        if common:
            eligible = [(b,c) for b,c in pairs if c in F[v-p,max(0,q-p)]]
            if not eligible:
                return False
        else:
            eligible = pairs
        if mode=="coupled" or mode=="separate" or h[2]<=2*v-2:
            first = eligible if mode=="coupled" else pairs
            if not any(fits(c,e) and fits(g,b) for b,c in first for e,g in pairs):
                return False
    if h[3]<=v+n2-2:
        left = [(b,c) for b,c in options(h,K,"LQ") if b in F[HK] and c in F[QK]]
        right = [(e,g) for e,g in options(h,K,"QL") if e in F[QK] and g in F[HK]]
        if not any(fits(c,e) and fits(g,b) for b,c in left for e,g in right):
            return False
    return True

om = sorted((x for x in product(range(4),repeat=5)
             if sum(x)==3 and 3 not in x[1:4]),reverse=True)
target = [81-(27*a+9*b+3*c+d) for a,b,c,d,e in om]
assert len(target)==32

out = {}
for mode in ("coupled","separate","dimension-only"):
    F,hist = fixed(core,lambda h,K,F: product_test(h,K,F,mode))
    A = F[4,0]
    out[mode] = A
    winners = [min((sum(h),h) for h in A if sum(h[5:])>=k) for k in range(32)]
    mismatch = next(((k,target[k],w) for k,w in enumerate(winners)
                     if target[k]!=w[0]),None)
    print(mode,"history",hist,"first disagreement",mismatch,
          "controls",control(F,35,5),control(F,41,6),flush=True)
    extra = A-out["coupled"]
    print("extra vs coupled:",sorted(extra) if len(extra)<=16 else len(extra))
print("lex threshold lengths",target)
```
