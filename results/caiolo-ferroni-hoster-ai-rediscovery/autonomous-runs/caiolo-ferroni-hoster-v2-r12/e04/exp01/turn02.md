```python
from pathlib import Path
import os, sys
work = Path("/home/runner/work/_temp/w/offset_lifts_7_wwivtu")
os.chdir(work)
sys.path.insert(0, str(work))
src = r'''
from functools import cache
from itertools import combinations
from math import comb
from orbits import bits, basis
import sympy as sp

S = 9
E = 160
X = 1 << E
Y = sp.Symbol("y")
def mask(bs):
    return sum(1 << (b-1) for b in bs)
def span(bs):
    a = [0]
    for b in bs:
        if b not in a:
            a += [b ^ z for z in a]
    return a
rk = [len(basis(m)) for m in range(32768)]
spaces = []
for m in range(32768):
    if m.bit_count() == (1 << rk[m])-1:
        spaces.append(m)
@cache
def subspaces(v):
    return tuple(m for m in spaces if not m & ~v)

@cache
def normalize(D,c):
    lin = {0:0}
    for b in bits(D):
        if b not in lin:
            cb = (c >> (b-1)) & 1
            lin.update({a^b:t^cb for a,t in lin.items()})
    return (c & D) ^ mask(b for b in bits(D) if lin[b])
def rows(D,a,b):
    a,b = normalize(D,a&D),normalize(D,b&D)
    non = sorted({a,b,a^b}-{0})
    return (non[0] if non else 0, non[1] if len(non)>1 else 0)
@cache
def thin(D,a,b):
    columns = [(j, j | (16*((a>>(j-1))&1)) | (32*((b>>(j-1))&1))) for j in bits(D)]
    # Only spans of subsets are needed; represent subspaces by bitsets of vectors.
    layer = {1:(0,)}
    ans = []
    i = 0
    while layer:
        nxt = {}
        for U,ls in layer.items():
            J = mask(j for j,p in columns if (U>>p)&1)
            ans.append((J,rk[J],i-rk[J]))
            for j,p in columns:
                if (U>>p)&1: continue
                ext = tuple(z^p for z in ls)
                W = U | sum(1<<z for z in ext)
                if W not in nxt:
                    nxt[W] = ls+ext
        layer = nxt
        i += 1
    return tuple(reversed(ans))
@cache
def gb(n,k):
    if k < 0 or k > n: return 0
    if k == 0: return 1
    return gb(n-1,k-1)+(1<<k)*gb(n-1,k)

@cache
def mobius(D,a,b):
    F = thin(D,a,b)
    # For #maps allowing J, invert containment on the thin-flat lattice.
    # A row expresses the exact-J count in the containing-T counts, grouped
    # by the pair (base rank of T, rank of offset sums of T).
    out = []
    for J,_,_ in F:
        m = {}
        for T,t,h in reversed(F):
            if J & ~T: continue
            mu = 1 if T==J else -sum(x for L,x in m.items() if not L & ~T)
            if mu: m[T] = mu
        out.append((J,tuple(sorted((t,h,x) for (t,h),x in
                    _aggregate(m,F).items() if x))))
    return tuple(out)
def _aggregate(m,F):
    d = {}
    for T,t,h in F:
        if T in m: d[t,h] = d.get((t,h),0)+m[T]
    return d

@cache
def counts(v,terms):
    return tuple(tuple((k,sum(mu*(gb(s-h,k-h) << ((s-k)*(v-t)))
                              for t,h,mu in terms if h<=k))
                       for k in range(s+1)) for s in range(S+1))
def finish(L,r):
    # L[j] sums packed b_F over strict lower flats of rank j.
    signed = sum((-v if (r-j)&1 else v) for j,v in enumerate(L) if v)
    shifted = sum(((-v if (r-j)&1 else v) << (E*(r-j))) for j,v in enumerate(L) if v)
    h,rem = divmod(signed-shifted,X-1)
    assert not rem
    return h-shifted,h
@cache
def plain(D,a,b):
    F = thin(D,a,b)
    bs = {}
    for J,t,h in reversed(F):
        if not J:
            bs[0] = 1
            continue
        L = [0]*(t+h)
        for T,u,g in F:
            if T!=J and not T&~J: L[u+g] += bs[T]
        bs[J] = finish(L,t+h)[0]
    return bs[D]

@cache
def state(A,D,a,b):
    vtop = rk[A|D]
    vmask = mask(z for z in span(basis(A|D)) if z)
    htop = bool(a)+bool(b)
    Ls = [[0]*(vtop+s) for s in range(S+1)]
    selfN = None
    for V in subspaces(vmask):
        v = rk[V]
        A1,D1 = A&V,D&V
        if rk[A1|D1]!=v: continue
        p,q = rows(D1,a,b)
        if not A1:
            for J,t,h in thin(D1,p,q):
                if t != v: continue
                j1,j2 = rows(J,p,q)
                val = plain(J,j1,j2)
                for s in range(htop,S+1): Ls[s][v+h] += val
            continue
        for J,terms in mobius(D1,p,q):
            if rk[A1|J] != v: continue
            n = counts(v,terms)
            if V==vmask and J==D:
                selfN = n
                continue
            j1,j2 = rows(J,p,q)
            lower = state(A1,J,j1,j2)[0]
            for s in range(htop,S+1):
                L = Ls[s]
                for k,ct in n[s]:
                    if ct:
                        assert ct>0 and lower[k] is not None
                        L[v+k] += ct*lower[k]
    assert selfN is not None
    bs = [None]*(S+1)
    hs = [None]*(S+1)
    for s in range(htop,S+1):
        for k,ct in selfN[s]:
            if k!=s and ct: Ls[s][vtop+k] += ct*bs[k]
        bs[s],hs[s] = finish(Ls[s],s+vtop)
    return tuple(bs),tuple(hs)
def Q(p,r):
    co = []
    for j in range(r):
        p,c = divmod(p,X)
        co.append(c)
    assert p==0 and co==co[::-1] and co[0]>0
    ans = []
    for k in range((r-1)//2+1):
        a = co[k]
        ans.append(a)
        for j in range(r-2*k):
            co[j+k] -= a*comb(r-1-2*k,j)
    assert not any(co)
    return tuple(ans)
def variation(signs):
    signs = [z for z in signs if z]
    return sum(a!=b for a,b in zip(signs,signs[1:]))
@cache
def cert(q):
    p = sp.Poly.from_list(q,gens=Y,domain=sp.QQ)
    k = 0
    while p.eval(0)==0:
        p = p.exquo(sp.Poly(Y,Y,domain=sp.QQ))
        k += 1
    f = p.sqf_part()
    chain = f.sturm()
    signs_a = [sp.sign(g.LC())*(-1)**g.degree() for g in chain]
    signs_b = [sp.sign(g.TC()) for g in chain]
    return k, f.degree(), variation(signs_a), variation(signs_b)
'''
(work/"solve.py").write_text(src)
from solve import *
import numpy as np, time
data = np.load("one.npy")
A,D = 0x8b,0x334
control = Q(state(A,D,0,0)[1][5],9)
print("zero-offset control",control,flush=True)
assert control==(1083895470,30194568002,141688930244,133712922886,12694919684)
for idx in (0, 29, 1000, 3000, 4800, 5600, len(data)-1):
    A,D,a=map(int,data[idx,:3])
    t=time.monotonic()
    hh=state(A,D,a,0)[1]
    result=[(s,Q(hh[s],4+s),cert(Q(hh[s],4+s))) for s in (7,9)]
    print(idx,hex(A),hex(D),hex(a),"results",result,"seconds",round(time.monotonic()-t,3),flush=True)
print("cache",state.cache_info(),mobius.cache_info(),plain.cache_info(),flush=True)
```
