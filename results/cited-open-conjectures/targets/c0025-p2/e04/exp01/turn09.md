```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
from time import monotonic
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

start = monotonic()
d = 24
I = bytes(range(d))
tail = bytes(range(d,256))
def prod(a,b):
    return b.translate(a+tail)

# The extended binary Golay code: cyclic [23,12,7] code plus parity at infinity.
F = sum(1<<j for j in (11,9,7,6,5,1,0))
code = [0]
for j in range(12):
    code += [w^(F<<j) for w in code]
code = [w | ((w.bit_count()%2)<<23) for w in code]
octads = {w for w in code if w.bit_count()==8}
dodecads = {w for w in code if w.bit_count()==12}
assert len(octads)==759 and len(dodecads)==2576
inf = 1<<23
heptads = sorted(w^inf for w in octads if w&inf)
assert len(heptads)==253
inc = np.array([[(w>>i)&1 for w in heptads] for i in range(23)],dtype=np.int32)

# Find a nonaffine automorphism fixing infinity using incidence-pattern refinement.
def design_map(images,a,b):
    k = len(images)
    if k==23:
        return bytes(images+[23])
    labels,na = np.unique(2*a+inc[k],return_inverse=True)
    target = np.bincount(na)
    for j in ([0,1,3][k:k+1] if k<3 else range(23)):
        if j in images:
            continue
        v = 2*b+inc[j]
        nb = np.searchsorted(labels,v)
        if nb.max()>=len(labels) or not np.array_equal(labels[nb],v):
            continue
        if not np.array_equal(np.bincount(nb,minlength=len(labels)),target):
            continue
        r = design_map(images+[j],na,nb)
        if r is not None:
            return r

z = np.zeros(253,dtype=np.int32)
extra = design_map([],z,z)
assert extra is not None
translation = bytes([(i+1)%23 for i in range(23)]+[23])
squares = bytes([(2*i)%23 for i in range(23)]+[23])
inversion = bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0])
G23 = [translation,squares,extra]
G24 = G23+[inversion]

def maskmap(p):
    tabs = []
    for j in (0,8,16):
        t = [0]
        for k in range(j,j+8):
            t += [a | (1<<p[k]) for a in t]
        tabs.append(t)
    return lambda v: tabs[0][v&255] | tabs[1][(v>>8)&255] | tabs[2][v>>16]

for g in G24:
    assert {maskmap(g)(w) for w in octads}==octads

def cycles(g):
    rem = set(range(d))
    cs = []
    while rem:
        v = min(rem)
        C = []
        while v in rem:
            rem.remove(v)
            C.append(v)
            v = g[v]
        cs.append(C)
    return sorted(cs,key=lambda C:-len(C))
def shape(g):
    return tuple(map(len,cycles(g)))
def powers(g):
    a = [I]
    t = g
    while t!=I:
        a.append(t)
        t = prod(g,t)
    return a

def normalizer(G,g,cs):
    # In a base adapted to g-cycles, enumerate solutions c*g = g^a*c.
    # A chosen c(b) forces the images of every point in the g-cycle of b.
    base,sg = G.schreier_sims_incremental(base=sum(cs,[])[:7])
    sg = [bytes(h.array_form) for h in sg]
    levels = []
    for b in base:
        tr = {b:I}
        todo = [b]
        for v in todo:
            for h in sg:
                w = h[v]
                if w not in tr:
                    tr[w] = prod(h,tr[v])
                    todo.append(w)
        levels.append(tr)
        sg = [h for h in sg if h[b]==b]
        if all(h==I for h in sg):
            break
    assert np.prod([len(t) for t in levels],dtype=np.int64)==G.order()
    lengths = [0]*d
    for C in cs:
        for i in C:
            lengths[i] = len(C)
    pw = powers(g)
    def solutions(h,first):
        def rec(k,c,forced):
            if k==len(levels):
                return int(prod(c,g)==prod(h,c))
            b,tr = base[k],levels[k]
            if forced[b]!=-1:
                t = tr.get(c.index(forced[b]))
                return 0 if t is None else rec(k+1,prod(c,t),forced)
            count = 0
            for u,t in tr.items():
                v = c[u]
                if lengths[v]!=lengths[b] or v in forced:
                    continue
                new = forced.copy()
                i = b
                while new[i]<0:
                    new[i] = v
                    i,v = g[i],h[v]
                count += rec(k+1,prod(c,t),new)
                if first and count:
                    return 1
            return count
        return rec(0,I,[-1]*d)
    cent = solutions(g,False)
    tot = 1+sum(solutions(pw[k],True) for k in range(2,len(pw)) if gcd(k,len(pw))==1)
    return cent*tot

def orbit(seed,gens):
    fs = [maskmap(g) for g in gens]
    def obj(f,v):
        return tuple(sorted(f(w) for w in v))
    todo,seen = [seed],{seed}
    for v in todo:
        for f in fs:
            w = obj(f,v)
            if w not in seen:
                todo.append(w)
                seen.add(w)
    return todo

def analyse(name,gens,order,objects,smallgens):
    G = PermutationGroup([Permutation(list(g)) for g in gens])
    assert G.order()==order
    # Distinct cycle shapes certify disjoint cyclic-subgroup classes.
    # Stop only when independently computed normalizer weights sum to |G|;
    # this proves no unresolved splitting or missing column remains.
    rng = Random(order)
    seen = {shape(I):(I,1,1,order)}
    total = 1
    t = I
    for _ in range(100000):
        if total==order:
            break
        for _ in range(11):
            t = prod(rng.choice(gens),t)
        cs = cycles(t)
        sig = tuple(map(len,cs))
        if sig in seen:
            continue
        k = lcm(*sig)
        phi = sum(gcd(j,k)==1 for j in range(k))
        norm = normalizer(G,t,cs)
        assert order%norm==0 and norm%k==0
        total += order//norm*phi
        assert total<=order
        seen[sig] = (t,k,phi,norm)
    assert total==order,(name,total,order)
    cols = sorted(seen.values(),key=lambda z:z[1])
    ci = {shape(t):j for j,(t,_,_,_) in enumerate(cols)}
    def marks(counts,h):
        row = []
        for j,(_,_,phi,norm) in enumerate(cols):
            m,r = divmod(counts[j]*norm,h*phi)
            assert not r
            row.append(m)
        return row
    x = []
    for i,(t,k,phi,norm) in enumerate(cols):
        row = marks(Counter(ci[shape(g)] for g in powers(t)),k)
        assert not any(row[i+1:])
        w,r = divmod(order-sum(m*z for m,z in zip(row,x)),row[i])
        assert not r and w==order//norm*phi
        x.append(w)
    assert sum(x)==order
    print(name,"complete cyclic columns",len(x),"computed in",round(monotonic()-start,1),flush=True)

    def evaluate(label,row):
        assert sum(m*w for m,w in zip(row,x))==order
        omitted = [(j,cols[j][1],w) for j,(m,w) in enumerate(zip(row,x)) if m==0]
        D = sum(w for _,_,w in omitted)
        print(name,label,"index",row[0],"D",D,"delta",Fraction(D,order),flush=True)
        if 325*D<=89*order:
            print("CANDIDATE",name,label,"G generators",list(map(list,gens)),
                  "omitted",omitted,"margin",89*order-325*D,flush=True)
        return D
    ds = []
    for label,seed,degree in objects:
        O = orbit(seed,gens)
        assert len(O)==degree,(name,label,len(O))
        row = []
        for t,_,_,_ in cols:
            f = maskmap(t)
            row.append(sum(tuple(sorted(f(w) for w in v))==v for v in O))
        ds.append(evaluate(label,row))
    label,ss,h = smallgens
    sg,known = [I],{I}
    for v in sg:
        for s in ss:
            w = prod(s,v)
            if w not in known:
                known.add(w)
                sg.append(w)
    assert len(sg)==h
    assert all(G.contains(Permutation(list(s))) for s in ss)
    ds.append(evaluate(label,marks(Counter(ci[shape(g)] for g in sg),h)))
    print(name,"minimum over",len(ds),"maximal rows",Fraction(min(ds),order),flush=True)

full = (1<<24)-1
h7 = heptads[0]
o8 = min(w for w in octads if not w&inf)
d12 = min(w for w in dodecads if w&inf)
tetrad = 15
sextet = tuple(sorted([tetrad]+[w^tetrad for w in octads if w&tetrad==tetrad]))
assert len(sextet)==6 and sum(sextet)==full
other = next(w for w in octads if not w&o8)
trio = tuple(sorted((o8,other,full^o8^other)))
assert all(w in octads for w in trio)

# The ATLAS lists seven maximal classes for M23 and eight for M24.
analyse("M23",G23,10200960,
        [("point",(1,),23),("duad",(3,),253),("heptad",(h7,),253),
         ("octad",(o8,),506),("undecad",(d12^inf,),1288),("triad",(7,),1771)],
        ("23:11",[translation,squares],253))
analyse("M24",G24,244823040,
        [("point",(1,),24),("duad",(3,),276),("octad",(o8,),759),
         ("dodecad pair",tuple(sorted((d12,full^d12))),1288),("sextet",sextet,1771),
         ("triad",(7,),2024),("trio",trio,3795)],
        ("PSL2(23)",[translation,inversion],6072))
```
