```python
from collections import Counter
from itertools import combinations
from math import lcm
import numpy as np
from pysat.solvers import Solver

# Rebuild the action in this run. The portable output is only 22 point
# images per model; no later computation needs a retained sandbox file.
def mask(B):
    return sum(1 << x for x in B)

def transmask(x, i):
    return x ^ ((3 << i) if ((x >> i) ^ (x >> (i+1))) & 1 else 0)

sm = [[transmask(x,i) for x in range(4096)] for i in range(11)]
g1 = tuple(range(1,11))+(0,11)
g2 = list(range(12))
for c in ((2,6,10,7),(3,9,4,5)):
    for x,y in zip(c,c[1:]+c[:1]):
        g2[x]=y
pentads=set(combinations(range(11),5))
while pentads:
    b=min(pentads); orbit={b}; todo=[b]
    while todo:
        b=todo.pop()
        for g in (g1,g2):
            c=tuple(sorted(g[x] for x in b))
            if c not in orbit:
                orbit.add(c); todo.append(c)
    if len(orbit)==66: break
    pentads-=orbit
assert len(orbit)==66
half=[2048+mask(b) for b in orbit]
witt=tuple(sorted(half+[4095^b for b in half]))

def coll(p,i):
    a=sm[i]
    return tuple(sorted(a[b] for b in p))

def oriented(p,i):
    blocks,o=p
    a=[sm[i][b] for b in blocks]
    inv=sum(x>y for k,x in enumerate(a) for y in a[k+1:])
    return tuple(sorted(a)),o^(inv%2)

pieces=[]; offset=0
for j,(base,move) in enumerate((
        (3,lambda b,i:sm[i][b]),((15,240,3840),coll),
        ((tuple(3<<(2*k) for k in range(6)),0),oriented),(witt,coll))):
    idx={base:0}; pts=[base]; rows=[]
    for p in pts:
        row=[]
        for i in range(11):
            q=move(p,i)
            if q not in idx: idx[q]=len(pts); pts.append(q)
            row.append(idx[q]+offset)
        rows.append(row)
    if j==0: internal=idx.copy()
    pieces.append(np.array(rows,np.int32).T)
    assert len(pts)==(66,5775,20790,5040)[j]
    offset+=len(pts)
S=np.concatenate(pieces,axis=1)
d=offset; ix=np.arange(d,dtype=np.int32)
triad=66; A=S[3]
def swap(i,j):
    return list(range(i,j))+list(reversed(range(i,j-1)))
def ev(w):
    g=ix
    for i in w: g=S[i,g]
    return g
hw=[[i] for i in (0,1,2,4,5,6,8,9,10)]
for i in (0,4): hw.append(sum((swap(i+k,i+4+k) for k in range(4)),[]))
H=np.array([ev(w) for w in hw])
jw=[[i] for i in (0,1,5,6,8,9,10)]
jw.append(swap(0,5)+swap(1,6)+swap(2,7)+swap(3,4))
J=np.array([ev(w) for w in jw])
assert np.all(H[:,triad]==triad)
assert all(np.array_equal(g[g],ix) for g in H)
assert all(np.array_equal(g[A],A[g]) for g in J)

def forest(gens, roots):
    oid=np.full(d,-1,np.int32); parent=oid.copy()
    step=np.full(d,-1,np.int8); reps=[]; layers=[]
    for r in roots:
        if oid[r]>=0: continue
        j=len(reps); reps.append(int(r))
        cur=np.array([r],np.int32); oid[r]=j; parent[r]=r; levels=[]
        while len(cur):
            ends=gens[:,cur].ravel()
            edges=np.flatnonzero(oid[ends]<0)
            nxt,first=np.unique(ends[edges],return_index=True)
            picked=edges[first]
            if not len(nxt): break
            prev=cur[picked%len(cur)]; k=picked//len(cur)
            oid[nxt]=j; parent[nxt]=prev; step[nxt]=k
            levels.append((nxt,prev,k)); cur=nxt
        layers.append(levels)
    return reps,oid,parent,step,layers

reps,oid,parent,step,layers=forest(H,range(d))
checks=forest(J,range(d))[0]
sizes=np.bincount(oid); rng=np.random.default_rng(20261203)
def hpath(x):
    w=[]
    while parent[x]!=x:
        w.append(int(step[x])); x=parent[x]
    return w[::-1]

eq=[]; columns=[]
for j,r in enumerate(reps):
    pts=ix[oid==j]; cand=ix[sizes[oid]==sizes[j]]
    # Every Schreier loop fixes r. Sampling loops only accelerates the
    # filter: the subsequent edge test checks equivariance exhaustively.
    for _ in range(64):
        x=int(rng.choice(pts)); k=int(rng.integers(len(H))); y=H[k,x]
        im=cand
        for a in hpath(x)+[k]+hpath(y)[::-1]: im=H[a,im]
        cand=cand[im==cand]
    ok=[]; maps=[]
    for q in cand:
        m=np.empty(d,np.int32); m[r]=q
        for nxt,prev,k in layers[j]: m[nxt]=H[k,m[prev]]
        if all(np.array_equal(m[g[pts]],g[m[pts]]) for g in H):
            ok.append(int(q)); maps.append(m[pts].copy())
    assert r in ok
    eq.append(ok); columns.append(np.array(maps).T)
width=np.array(list(map(len,eq)))
starts=np.cumsum([0]+width.tolist())
assert len(reps)==22 and starts[-1]==81 and len(checks)==116
M=np.full((d,int(max(width))),-1,np.int32)
for j,m in enumerate(columns): M[ix[oid==j],:width[j]]=m
print("Canonical H-orbit representatives:",reps,flush=True)

def choices(x): return range(int(width[oid[x]]))
def var(x,k): return int(starts[oid[x]]+k+1)
def require(ante,x,y):
    ks=np.flatnonzero(M[x]==y)
    assert len(ks)<=1
    return [-a for a in ante]+([var(x,ks[0])] if len(ks) else [])

clauses=[]
for r in reps:
    vs=[var(r,k) for k in choices(r)]
    clauses.append(vs)
    clauses.extend([-v,-w] for i,v in enumerate(vs) for w in vs[i+1:])
    for k in choices(r): clauses.append(require([var(r,k)],M[r,k],r))
clauses.extend((require([],triad,triad),require([],internal[24],A[triad])))
for x in checks:
    ax=A[x]
    for k in choices(x):
        z=A[M[x,k]]
        for l in choices(ax):
            clauses.append(require([var(x,k),var(ax,l)],z,A[M[ax,l]]))

stats=Counter(); survivors=[]
with Solver(bootstrap_with=clauses) as solver:
    while solver.solve():
        pos=set(solver.get_model())
        ks=np.array([next(k for k in choices(r) if var(r,k) in pos) for r in reps])
        solver.add_clause([-var(r,k) for r,k in zip(reps,ks)])
        stats["braid"]+=1
        t=M[ix,ks[oid]]
        assert np.array_equal(t[t],ix) and np.array_equal(t[A[t]],A[t[A]])
        if np.count_nonzero(t==ix)!=3511: continue
        stats["3511 fixed"]+=1
        gens=np.vstack((S,t)); base=internal[3]
        _,ids,par,st,_=forest(gens,[base])
        if np.min(ids)<0: continue
        stats["transitive"]+=1
        memo={base:S[0]}
        def tq(q):
            q=int(q)
            if q not in memo:
                g=gens[st[q]]
                memo[q]=g[tq(par[q])[g]]
            return memo[q]
        if not np.array_equal(tq(triad),t): continue
        for r in reps:
            u=tq(r)
            if not np.array_equal(t[u[t]],tq(t[r])): break
            v=t[u]
            if r==triad:
                if not np.array_equal(v,ix): break
            elif t[r]==r:
                if not np.array_equal(v[v],ix) or np.array_equal(v,ix): break
            else:
                if not np.array_equal(v[v[v]],ix) or np.array_equal(v,ix): break
        else:
            stats["Fischer checks"]+=1; survivors.append(t.copy())
print("SAT and exact permutation filters:",dict(stats),flush=True)
assert survivors

m0=66+5775
q=ev(swap(0,2)+swap(1,3))[m0]
flip=ix.copy(); flip[m0:m0+20790]=-1; flip[m0]=q
for nxt,prev,k in forest(S,[m0])[4][0]: flip[nxt]=S[k,flip[prev]]
assert q!=m0 and np.array_equal(flip[flip],ix)
assert all(np.array_equal(g[flip],flip[g]) for g in S)
remaining=set(range(len(survivors))); inequivalent=[]
while remaining:
    j=min(remaining); t=survivors[j]; u=flip[t[flip]]
    remaining-={k for k in remaining if np.array_equal(survivors[k],t)
                or np.array_equal(survivors[k],u)}
    inequivalent.append(t)
    print("Portable t[reps]:",t[reps].tolist(),flush=True)
print("Models modulo the orientation flip:",len(inequivalent),flush=True)

# Look beyond the S12 fusion signatures without guessing ATLAS labels.
# For s the product of two involutions the first involution inverts s.
# Thus c=s^-1, h=s^2, ch=s. In <a,b> the rotation class is {s,s^-1},
# giving exact LOCAL coefficient 1 for every mixed order tested here.
if len(inequivalent)==1:
    t=inequivalent[0]; gens=np.vstack((S,t))
    def word(w):
        p=ix
        for k in w: p=gens[k,p]
        return p
    def powp(a,n):
        r=ix
        while n:
            if n&1: r=a[r]
            n//=2
            if n: a=a[a]
        return r
    def cycles(p):
        seen=np.zeros(d,bool); cnt=Counter()
        for x in range(d):
            if seen[x]: continue
            y=x; n=0
            while not seen[y]:
                seen[y]=True; n+=1; y=p[y]
            cnt[n]+=1
        return cnt
    # The involutions are S12 cycle shapes 2^j, conjugated by words
    # in the reconstructed Fi23 generators (index 11 denotes t).
    invs=[word(list(range(0,2*j,2))) for j in range(1,7)]
    old={
        6:{(1,27,3511),(3,27,183),(9,27,183),(9,135,183),(11,135,695),
           (15,135,183),(15,351,183),(37,135,3511),(45,135,183),
           (47,351,695),(127,3511 if False else 351,3511)},
        12:{(1,11,31,135,695),(3,11,63,135,695),(3,15,39,351,183),
            (7,47,31,351,695),(15,47,63,351,695)},
        18:{(1,3,1,27,3511)},24:{(1,3,7,15,39,351,183)}}
    fresh={}; rng=np.random.default_rng(230009)
    for trial in range(160):
        i,j=map(int,rng.integers(6,size=2))
        w=rng.integers(12,size=42).tolist()
        w[8]=w[20]=w[32]=11
        g=word(w); gi=np.empty_like(g); gi[g]=ix
        a=invs[i]; b=g[invs[j][gi]]; s=a[b]
        counts=cycles(s); n=lcm(*counts)
        z=n
        for p in (2,3):
            while z%p==0: z//=p
        if z!=1 or n%6: continue
        ds=[v for v in range(1,n) if n%v==0]
        sig=tuple(sum(l*m for l,m in counts.items() if v%l==0) for v in ds)
        if sig in old.get(n,set()) or (n,sig) in fresh: continue
        c=b[a]; h=s[s]
        assert np.array_equal(c[h],s) and not np.array_equal(h,ix)
        assert np.array_equal(a[s[a]],c) and not np.array_equal(c,s)
        assert sum(any(np.array_equal(x[h],y) for y in (s,c)) for x in (s,c))==1
        fresh[n,sig]=(i+1,j+1,w)
    print("New signatures outside S12; exponent 2, exact dihedral k=1.")
    print("Witness notation: i,j,generator word w; a=2^i on consecutive"
          " pairs, b=w(2^j)w^-1, s=ab. Words act leftward in list order.")
    for key,val in sorted(fresh.items()): print(key,val)
```
