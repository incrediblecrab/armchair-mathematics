```python
from collections import Counter
from math import comb
import numpy as np

def L(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def products(p, q):
    return [2*L(p+2*r, r)*L(q+8-2*r, 4-r) for r in range(5)]

def bits(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

def ids(mask):
    while mask:
        z = mask & -mask
        yield z.bit_length()-1
        mask ^= z

def newton(f, base, deg):
    row = [f(base+j) for j in range(deg+1)]
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    return out

pref = np.array([[(m & ((1<<j)-1)).bit_count() for m in range(512)]
                 for j in range(10)], dtype=np.int16)
H = np.maximum.reduce([row[:,None]+row-j for j,row in enumerate(pref)])
V = [(a,m,b) for a in range(10) for b in range(10) for m in range(512)
     if H[m,m] >= max(2*a,2*(m.bit_count()+b)-9)]
a,m,b = np.array(V,dtype=np.int16).T
k = pref[9,m]+b
C = H[m[:,None],m] >= np.maximum(a[:,None]+a,k[:,None]+k-9)
N = [bits(row) for row in C]
deg = [s.bit_count() for s in N]
quart = [V.index((r,(1<<(2*r+e))-1,4-r)) for r in range(5) for e in range(2)]
assert set(quart) == set(np.flatnonzero(a+b>=4))
assert all(C[u,v] == (abs(i-j)<=1) for i,u in enumerate(quart) for j,v in enumerate(quart))

common = []
for i in range(9):
    u,v = quart[i:i+2]
    r,e = divmod(i,2)
    s = 4-r
    j,h = (2*r,2*r+1) if not e else (2*r+2,2*r+1)
    inside = (a+j-pref[j,m]<=r+e) & (k-pref[h,m]<=s)
    common.append(int((C[u]&C[v]).sum()))
    assert not ((C[u]&C[v]) & ~inside).any()
print("two-quartic edges in path order: common closed-neighborhood sizes",common)

# Check the two gap identities as polynomial identities: after clearing
# constant denominators both sides have degree at most five in each variable.
for r in range(4):
    s = 4-r
    for p in range(1,7):
        for q in range(1,7):
            x,y = p+2*r+1,q+2*s-1
            container = L(x,r)*L(y,s)+L(x,r+1)*L(y,s-1)
            B = products(p,q)
            assert (r+1)*(B[r]-container) == comb(x-1,r)*(
                (r+1)*comb(y,s)-(p-1)*L(y,s-1))
            assert s*(B[r+1]-container) == comb(y-1,s-1)*(
                s*comb(x,r+1)-(q-1)*L(x,r))
# Telescoping identity certifying the inequalities used in selecting a gap:
# m*C(m-1,k) - (m-2k)*L(m,k) = sum_i 2(k-i)*C(m,i).
for t in range(4):
    assert not any(newton(lambda m: m*comb(m-1,t)-(m-2*t)*L(m,t)
                          -sum(2*(t-i)*comb(m,i) for i in range(t+1)),
                          t+1,t+1))
print("adjacent-container gap identities and nonnegative remainder identities: exact")

lo = [i for i in range(len(V)) if i not in quart]
mult = Counter((V[i][0],V[i][2]) for i in lo)
def U(q):
    return sum(c*comb(q,a)*comb(q,b) for (a,b),c in mult.items())
gap = lambda q: L(q+8,4)-U(q)
assert newton(U,0,3) == [512,612,448,160]
assert newton(gap,616,4) == [9056237,9911845,95993,465,1]
assert all(gap(q)<0 for q in range(1,616))

# Exact zero-quartic upper bounds certified by the integer duals in turn 2.
ub0 = {
    2: [966,1296,1744,2280,2912,3812,4894,6176],
    3: [1664,2110,2724,3468,4326,5304,6408,7676,9412],
    4: [2666,3284,4026,5012,6132],
    5: [4032,4852,5744,6960],
    6: [9360],
}
zero = {(p,q):u for p,values in ub0.items()
        for q,u in enumerate(values,9 if p==6 else p)}
assert len(zero)==27 and all(u<=max(products(p,q)) for (p,q),u in zero.items())

# Recheck every finite case with p>=2, now distinguishing an impossible
# forced type from a feasible one. Its lower-degree part is also a clique
# of the zero branch, so the turn-2 bound can be reused after adding its weight.
ps = np.concatenate([np.arange(2,q+1,dtype=np.int64) for q in range(2,616)])
qs = np.repeat(np.arange(2,616,dtype=np.int64),np.arange(1,615))
basis = sorted(set((x,y) for x,_,y in V))
t = [basis.index((x,y)) for x,_,y in V]
choose = np.array([[comb(i,j) for i in range(616)] for j in range(5)],dtype=np.int64)
balls = np.array([[L(i+2*j,j) for i in range(616)] for j in range(5)],dtype=np.int64)
W = np.array([choose[x,ps]*choose[y,qs] for x,y in basis])
B = np.maximum.reduce([2*balls[r,ps]*balls[4-r,qs] for r in range(5)])
assert len(B)==188805 and sum(comb(615,x)*comb(615,y) for x,_,y in V)<2**62

orders = [(0,0),(2,2),(2,3),(2,8),(5,8),(5,20),(16,16),(16,64)]
def color_signatures(vs,p,q):
    weights = [comb(p,x)*comb(q,y) for x,y in basis]
    blocked,classes = [],[]
    for v in sorted(vs,key=lambda v:(-weights[t[v]],-deg[v],v)):
        bit = 1<<v
        for j,mask in enumerate(blocked):
            if not mask&bit:
                blocked[j] |= N[v]
                classes[j].append(v)
                break
        else:
            blocked.append(N[v])
            classes.append([v])
    for cl in classes:
        mask = sum(1<<v for v in cl)
        assert all((mask & N[v]) == 1<<v for v in cl)
    return Counter(sum(1<<j for j in {t[v] for v in cl}) for cl in classes)

pending = []
residual_singles = []
for label,f in enumerate([None]+quart):
    vs = [v for v in lo if f is None or C[f,v]]
    extra = np.zeros_like(B) if f is None else W[t[f]]
    raw = np.bincount([t[v] for v in vs],minlength=len(basis)) @ W + extra
    active = np.flatnonzero((raw>B) & ((f is None) | (extra>0)))
    count_raw = len(active)
    for pp,qq in orders:
        if not len(active):
            break
        upper = extra[active].copy()
        for sig,count in color_signatures(vs,pp,qq).items():
            upper += count*np.maximum.reduce([W[j,active] for j in ids(sig)])
        active = active[upper>B[active]]
    for i in active:
        p,q = int(ps[i]),int(qs[i])
        upper = zero.get((p,q))
        if upper is not None:
            upper += int(extra[i])
        if f is not None:
            residual_singles.append((label,p,q,int(extra[i]),upper,int(B[i])))
        if upper is None or upper>B[i]:
            pending.append((label,p,q))
    print("branch, raw feasible survivors, color survivors:",label,count_raw,len(active))
print("feasible singles needing more than coloring (branch,p,q,forced weight,upper,B):",
      residual_singles)
print("remaining branch decisions for p>=2:",pending)

# The p=1 boundary has a separate exact certificate: (1.1) and Katona on
# n-1=q+9 points give the count 2*L(q+8,4), realized by radius zero.
assert all(max(products(1,q))==2*L(q+8,4) for q in range(1,616))
print("p=1, q=1..7 exact boundary maxima:",[2*L(q+8,4) for q in range(1,8)])
print("finite p>=2 pairs checked:",len(B),"; q>=616 covered by the Newton tail.")
```
