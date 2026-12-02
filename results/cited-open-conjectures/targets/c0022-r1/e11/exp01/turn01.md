```python
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="orbital_search_", dir="."))
source = r'''
from collections import Counter
from itertools import combinations
import numpy as np
import sympy as s
from sympy.combinatorics import Permutation, PermutationGroup

I = bytes(range(24))
ALL = (1 << 24) - 1
def inv(g):
    return bytes(sorted(range(24), key=g.__getitem__))
def table(g):
    return bytes.maketrans(I, g)
def perm(g):
    return Permutation(list(g), size=24)
def raw(p):
    return bytes(p(i) for i in range(24))
def transform(g):
    tabs = []
    for j in (0, 8, 16):
        t = [0]*256
        for n in range(1,256):
            v = n & -n
            t[n] = t[n-v] | (1 << g[j+v.bit_length()-1])
        tabs.append(t)
    a,b,c = tabs
    def mask(x):
        return a[x&255] | b[(x>>8)&255] | c[x>>16]
    def obj(x):
        if len(x)==1:
            return (mask(x[0]),)
        return tuple(sorted(map(mask,x)))
    return obj

P = sum(1<<j for j in (0,1,5,6,7,9,11))
code = [0]
for j in range(12):
    code += [w ^ (P<<j) for w in code]
code = [w | ((w.bit_count()%2)<<23) for w in code]
octads = sorted(w for w in code if w.bit_count()==8)
dodecads = sorted(w for w in code if w.bit_count()==12)
assert len(octads)==759 and len(dodecads)==2576
Oset = set(octads)
def preserves(g):
    f = transform(g)
    return all(f((w,))[0] in Oset for w in octads)
a = bytes([(i+1)%23 for i in range(23)]+[23])
c = bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0])
b = list(I)
for cyc in ((3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)):
    for i,j in zip(cyc,cyc[1:]+cyc[:1]):
        b[i-1]=j-1
b = bytes(b)
neg = bytes([(-i)%23 for i in range(23)]+[23])
bn = bytes(neg[b[neg[i]]] for i in range(24))

def fifth_stabilizer():
    # Match the multiset of intersection patterns with already assigned points.
    members = [[i for i,w in enumerate(octads) if w>>p&1] for p in range(24)]
    src = [0]*759
    profiles = []
    for p in range(24):
        profiles.append(sorted(src[i] for i in members[p]))
        for i in members[p]:
            src[i] |= 1<<p
    def rec(xs, used, dst):
        p = len(xs)
        if p==24:
            yield bytes(xs)
            return
        for q in ([p] if p<5 else range(24)):
            if used>>q&1 or sorted(dst[i] for i in members[q])!=profiles[p]:
                continue
            nd = dst.copy()
            for i in members[q]:
                nd[i] |= 1<<p
            yield from rec(xs+[q],used|(1<<q),nd)
    yield from rec([],0,[0]*759)

assert preserves(a) and preserves(c)
mg = [a,c]
for g in (b,bn):
    if preserves(g):
        mg.append(g)
        break
M24 = PermutationGroup([perm(g) for g in mg])
if M24.order()!=244823040:
    for g in fifth_stabilizer():
        if not M24.contains(perm(g)):
            mg.append(g)
            M24 = PermutationGroup([perm(h) for h in mg])
            if M24.order()==244823040:
                break
assert M24.order()==244823040

def scores(B,C):
    x=s.Symbol('x')
    d=len(B)
    b=list(B)+[0]; c=[0]+list(C); k=b[0]
    a=[k-b[j]-c[j] for j in range(d+1)]
    f,g=s.Poly(1,x),s.Poly(x-a[0],x)
    for j in range(1,d+1):
        f,g=g,g*s.Poly(x-a[j],x)-b[j-1]*c[j]*f
    factors=g.factor_list()[1]
    roots=sorted((lo,hi,h) for h,m in factors for (lo,hi),n in
                 h.intervals(eps=s.Rational(1,10**8)))
    assert len(roots)==d+1 and roots[-1][:2]==(k,k)
    lo,hi,h=roots[-2]
    h=h.set_domain(s.QQ)
    u=[s.Poly(1,x,domain=s.QQ),s.Poly(x/k,x,domain=s.QQ)]
    for j in range(1,d):
        u.append(((s.Poly(x-a[j],x)*u[j]-c[j]*u[j-1]).mul_ground(s.Rational(1,b[j]))).rem(h))
    def sign(q):
        q=q.rem(h)
        if q.is_zero:
            return 0
        l,r=lo,hi
        while True:
            L=R=s.S.Zero
            for v in q.all_coeffs():
                pr=(L*l,L*r,R*l,R*r)
                L,R=min(pr)+v,max(pr)+v
            if L>0: return 1
            if R<0: return -1
            l,r=h.refine_root(l,r,eps=(r-l)/4)
    def D(i,j):
        return i*i*(1-u[j])-j*j*(1-u[i])
    return (str(h.as_expr()),str((lo,hi)),
            [(i,sign(D(i,d-1)),sign(D(i,d))) for i in range(d//2+1,d-1)])

def screen(name,gens,order,base):
    base=tuple(sorted(base))
    gg=[transform(g) for g in gens]
    gt=[table(g) for g in gens]
    states=[base]; index={base:0}; trans=[I]; edges=[]
    for i,z in enumerate(states):
        row=[]
        for fg,tg in zip(gg,gt):
            w=fg(z)
            j=index.get(w)
            if j is None:
                j=len(states); index[w]=j; states.append(w)
                trans.append(trans[i].translate(tg))
            row.append(j)
        edges.append(row)
    n=len(states)
    assert order%n==0
    target=order//n
    H=PermutationGroup([perm(I)])
    hg=[]
    for i,row in enumerate(edges):
        if H.order()==target: break
        for t,j in zip(gt,row):
            h=trans[i].translate(t).translate(table(inv(trans[j])))
            if h!=I and not H.contains(perm(h)):
                assert transform(h)(base)==base
                hg.append(h); H=PermutationGroup([perm(g) for g in hg])
                if H.order()==target: break
    assert H.order()==target
    hh=[transform(h) for h in hg]
    lab=[-1]*n; reps=[]; sizes=[]
    for i in range(n):
        if lab[i]>=0: continue
        r=len(reps); reps.append(i); lab[i]=r; q=[i]
        for j in q:
            for fh in hh:
                v=index[fh(states[j])]
                if lab[v]<0: lab[v]=r; q.append(v)
        sizes.append(len(q))
    rank=len(reps)
    print(name,"degree",n,"stabilizer",target,"rank",rank,"subdegrees",sizes,flush=True)
    if rank<6: return
    labs=np.array(lab,dtype=np.int64)
    T=np.zeros((rank,rank,rank),dtype=np.int64)
    star=[]
    for y,v in enumerate(reps):
        F=transform(inv(trans[v]))
        images=np.fromiter((lab[index[F(w)]] for w in states),np.int64,count=n)
        star.append(int(images[0]))
        T[:,y,:]=np.bincount(images*rank+labs,minlength=rank**2).reshape(rank,rank)
    assert all(star[star[i]]==i for i in range(rank))
    assert np.all(T.sum(axis=2)==np.array(sizes)[:,None])
    if not all(np.array_equal(T[i]@T[j],T[j]@T[i])
               for i,j in combinations(range(rank),2)):
        print("  not multiplicity-free",flush=True); return
    blocks=[tuple(sorted({i,star[i]})) for i in range(1,rank) if i<=star[i]]
    mats=[T[list(bb)].sum(axis=0) for bb in blocks]
    counts=Counter(); found=[]
    def visit(A,start,chosen):
        dist=[-1]*rank; dist[0]=0; q=[0]
        for y in q:
            for z in np.flatnonzero(A[y]):
                if dist[z]<0: dist[z]=dist[y]+1; q.append(int(z))
        d=max(dist)
        if len(q)==rank and d<=4:
            counts["diam<=4 (including supersets)"]+=1<<(len(blocks)-start)
            return
        if len(q)<rank:
            counts["disconnected"]+=1
        else:
            counts["connected d>=5"]+=1
            layers=[[j for j in range(rank) if dist[j]==i] for i in range(d+1)]
            B=[]; C=[]; regular=True
            for i,L in enumerate(layers):
                vals=A[L]@np.array([[int(dist[z]==t) for t in (i-1,i,i+1)]
                                     for z in range(rank)],dtype=np.int64)
                if np.any(vals!=vals[0]): regular=False; break
                if i: C.append(int(vals[0,0]))
                if i<d: B.append(int(vals[0,2]))
            if regular:
                found.append((chosen,B,C,scores(B,C)))
        for j in range(start,len(blocks)):
            visit(A+mats[j],j+1,chosen+(blocks[j],))
    visit(np.zeros_like(T[0]),0,())
    assert sum(counts.values())==1<<len(blocks)
    print("  blocks",len(blocks),"accounting (includes empty union)",dict(counts),
          "DR survivors",found,flush=True)
'''
(work/"orb.py").write_text(source)
import sys
sys.path.insert(0,str(work.resolve()))
from orb import *
print("Reusable module:",work/"orb.py",flush=True)
O=octads[0]; U=next(w for w in octads if not (w&O))
W=dodecads[0]; T=15
sextet=(T,)+tuple(w^T for w in octads if (w&T)==T)
assert len(sextet)==6 and sum(sextet)==ALL
for name,base in [
    ("M24/tetrad",(T,)), ("M24/sextet",sextet), ("M24/trio",(O,U,ALL^O^U)),
    ("M24/dodecad",(W,)), ("M24/dodecad-pair",(W,ALL^W)),
    ("M24/point-in-octad",(O,O&-O)), ("M24/point-outside-octad",(O,(ALL^O)&-(ALL^O))),
    ("M24/point-in-dodecad",(W,W&-W))]:
    screen(name,mg,244823040,base)
```
