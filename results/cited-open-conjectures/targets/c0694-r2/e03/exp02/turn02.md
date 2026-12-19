```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np
import sympy as sp

# Compress the obstruction already found, using units of one right H-coset.
# This counts every proposed B-column, without assuming left K-invariance.
def tab(p):
    return bytes(p) + bytes(256-len(p))

def inv(p):
    q = bytearray(len(p))
    for i,j in enumerate(p):
        q[j] = i
    return bytes(q)

def affine(d):
    def ext(v):
        if len(v) == 1 << d:
            for a in range(1 << d):
                yield bytes(x^a for x in v)
        else:
            for a in range(1,1 << d):
                if a not in v:
                    yield from ext(v+[x^a for x in v])
    yield from ext([0])

def parity(p):
    return sum(a>b for a,b in combinations(p,2)) % 2

F = list(affine(3))
geom, reps = {}, []
for p in permutations(range(8)):
    p = bytes(p)
    if p not in geom:
        i = len(reps)
        reps.append(p)
        t = tab(p)
        for f in F:
            geom[f.translate(t)] = i
from functools import lru_cache
@lru_cache(None)
def act(p):
    t = tab(p)
    return [geom[r.translate(t)] for r in reps]

H = list(affine(4))
U = bytes(range(16))
local, data, packets = {}, [], []
for s0 in combinations(U,8):
    s = bytes(s0)
    if s in local:
        continue
    c = bytes(x for x in U if x not in s)
    lab = bytearray(16)
    for i in range(8):
        lab[s[i]] = lab[c[i]] = i
    tl = tab(lab)
    k = len(data)
    aa,bb = [],[]
    for h in H:
        t = tab(h)
        a = s.translate(t)
        v = bytes(sorted(a))
        if v not in local:
            local[v] = k,tab(inv(h).translate(tl))
        if v == s:
            aa.append(act(a.translate(tl)))
            bb.append(act(c.translate(t).translate(tl)))
    A,D = np.array(aa,dtype=np.int16),np.array(bb,dtype=np.int16)
    idx = np.full((30,30),-1,dtype=int)
    for i,j in product(range(30),repeat=2):
        if idx[i,j] >= 0:
            continue
        orb = np.unique(30*A[:,i]+D[:,j])
        stab,r = divmod(len(A),len(orb))
        assert not r
        ne,r = divmod(1344**2,stab)
        assert not r
        g = reps[i].translate(tab(s))+reps[j].translate(tab(c))
        idx.flat[orb] = len(packets)
        packets.append((g,parity(g),ne,(k,int(D[:,j].min())),k))
    data.append(idx)
del H

def lookup(g):
    k,t = local[bytes(sorted(g[:8]))]
    return int(data[k][geom[g[:8].translate(t)],geom[g[8:].translate(t)]])

def key(i,kind):
    g,_,_,one,split = packets[i]
    if kind == "split":
        return split
    if kind == "one affine half":
        return one
    if kind == "interchangeable affine halves":
        return min(i,lookup(g[8:]+g[:8]))
    return i

def groups(par,kind):
    d = {}
    for i,p in enumerate(packets):
        if p[1] == par:
            d.setdefault(key(i,kind),[]).append(i)
    return list(d.values())

def equations(kind):
    ev,od = groups(0,kind),groups(1,kind)
    rowid = {k:i for i,ls in enumerate(od) for k in ls}
    M = np.zeros((len(od),len(ev)),dtype=int)
    for j,ls in enumerate(ev):
        for u,k in enumerate(ls):
            g = bytearray(packets[k][0])
            cnt = np.zeros(len(od),dtype=int)
            for a,b in combinations(range(16),2):
                g[a],g[b] = g[b],g[a]
                cnt[rowid[lookup(bytes(g))]] += 1
                g[a],g[b] = g[b],g[a]
            if u:
                assert np.array_equal(cnt,M[:,j])
            else:
                M[:,j] = cnt
    sizes = lambda groups: np.array([sum(packets[i][2] for i in ls) for ls in groups])
    ne,no = sizes(ev),sizes(od)
    assert np.array_equal(M@ne,120*no) and sum(ne)==32432400
    return sp.Matrix(M),ne,no,ev,od

for kind in ("split","one affine half","interchangeable affine halves","ordered affine halves"):
    M,ne,no,ev,od = equations(kind)
    ker = M.nullspace()
    print(kind,"dimensions",M.shape,"nullity",len(ker),flush=True)
    # A sparse integer functional y annihilating the rational kernel forces
    # y*x = y*ne/120. A nonintegral value rules out integer x.
    sig = [tuple(v[j] for v in ker) for j in range(len(ev))]
    found = None
    for j,a in enumerate(sig):
        if not any(a) and ne[j]%120:
            found = [(j,1)]
            break
    if found is None:
        for i,j in combinations(range(len(ev)),2):
            for m in (-2,-1,1,2):
                if all(a+m*b==0 for a,b in zip(sig[i],sig[j])) and (ne[i]+m*ne[j])%120:
                    found = [(i,1),(j,m)]
                    break
            if found:
                break
    if found:
        y = sp.zeros(len(ev),1)
        for i,m in found:
            y[i] = m
        z,params = M.T.gauss_jordan_solve(y)
        z = z.subs(dict.fromkeys(params,0))
        den = int(sp.ilcm(*[v.q for v in z]))
        w = [int(den*v) for v in z]
        assert sp.Matrix(w).T*M == den*y.T
        rhs = sum(a*int(b) for a,b in zip(w,no))
        assert rhs % den
        print("Forced functional",found,"=",sp.Rational(rhs,den),
              "representatives",[(list(packets[ev[i][0]][0]),m) for i,m in found])
        print("Integer row certificate denominator",den,"rhs",rhs,"w",w,flush=True)
        if len(ev)<=40:
            print("Orbit sizes (odd right cosets)",no.tolist())
        break
```
