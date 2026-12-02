```python
from collections import Counter
import time
import numpy as np

start = time.monotonic()
J = (0, 1, 3, 4, 5)
def word(s): return tuple(map(int, s))
def text(w): return ''.join(map(str, w)) or 'e'

# Independent full-group audit. In a fixed reduced expression for a top W,
# every left inversion label of every y <= W is v(alpha_i) for a subword v
# of the prefix before an occurrence of i. Enumerate this finite superset.
rho = (1,)*6
def root_step(i, r):
    a = list(r)
    a[i] = (sum(r[j] for j in J) if i == 2 else r[2]) - r[i]
    return tuple(a)

def step(i, p):
    a = list(p)
    for j in (J if i == 2 else (2,)):
        a[j] += p[i]
    a[i] = -p[i]
    return tuple(a)

def act(w, p=rho):
    for i in reversed(w):
        p = step(i,p)
    return p

def reduced(p):
    w = []
    while p != rho:
        i = next(i for i in range(6) if p[i] < 0)
        w.append(i)
        p = step(i,p)
    return tuple(w)

def below(p, w):
    for i in w:
        if p[i] < 0: p = step(i,p)
    return p == rho

def full_audit(U, X, Z):
    W, x, z = (s+J for s in (U,X,Z))
    assert all(len(reduced(act(s))) == len(s) for s in (W,x,z))
    assert below(act(x),z) and below(act(z),W)
    roots = set()
    for k,i in enumerate(W):
        B = {tuple(int(j == i) for j in range(6))}
        for j in reversed(W[:k]):
            B |= {root_step(j,r) for r in B}
        roots.update(r if max(r)>0 else tuple(-c for c in r) for r in B)
    labels = [(r, tuple(2*r[i] - (sum(r[j] for j in J) if i == 2 else r[2])
                        for i in range(6))) for r in sorted(roots)]
    def incident(p):
        for r,Ar in labels:
            m = sum(k*b for k,b in zip(p,r))
            assert m
            t = tuple(k-m*b for k,b in zip(p,Ar))
            if below(t,W):
                yield r,t
    def maximal(y):
        iy = act(y[::-1])
        return all(iy[i] < 0 for i in J)
    assert all(maximal(s) for s in (W,x,z))
    near = list(incident(act(x)))
    ups = []
    down = 0
    for r,t in near:
        y = reduced(t)
        if len(y) < len(x):
            down += 1
        elif maximal(y):
            # Express the maximal endpoint as its minimum followed by 01345.
            ym = reduced(act(y,act(J)))
            assert act(ym+J) == t
            ups.append((r,text(ym),len(y),sum(1 for _ in incident(t))))
    assert down == len(x)
    print('FULL-GROUP AUDIT, minimal words W,x,z:',*(text(s) for s in (U,X,Z)),
          'lengths:',tuple(map(len,(W,x,z))),
          'number of candidate positive root labels:',len(labels),
          'degree x (down,up):',(down,len(near)-down),
          'degree z:',sum(1 for _ in incident(act(z))),
          'all upward maximal neighbors (left root,minimal word,length,full degree):',
          sorted(ups,key=lambda t:(t[2],t[0])),flush=True)
    return len(near), ups

U0 = word('252342152342152342152032')
X0 = word('32452132052')
Z0 = word('3242352132052')
dx, ups = full_audit(U0,X0,Z0)
assert dx == 29 and [(l,d) for _,_,l,d in ups if d>29] == [(19,30)]

class Orbit:
    def __init__(self,n):
        self.n = n
        self.J = tuple(i for i in range(n) if i != 2)
    def c(self,v,i): return (v >> (10*i)) & 1023
    def h(self,v,i):
        return ((1+sum(self.c(v,j) for j in self.J)) if i == 2
                else self.c(v,2)) - 2*self.c(v,i)
    def s(self,v,i):
        d = self.h(v,i)
        c = self.c(v,i)+d
        assert np.all((c>=0) & (c<1024))
        return v+(d << (10*i))
    def rep(self,v):
        w = []
        while v:
            i = next(i for i in range(self.n) if self.h(v,i)<0)
            w.append(i)
            v = self.s(v,i)
        return tuple(w)
    def act(self,w):
        v = 0
        for i in reversed(w): v = self.s(v,i)
        return v
    def perm(self,v,o):
        return ((self.c(v,2) << 20) +
                sum(self.c(v,i) << (10*j) for i,j in zip(o,self.J)))
    def canon(self,v):
        return self.perm(v,sorted(self.J,key=lambda i:self.c(v,i)))

old,new = Orbit(5),Orbit(6)
def folding_parents(w):
    parents = []
    for ii,i in enumerate(J):
        for j in J[ii+1:]:
            m = dict(zip([k for k in J if k!=j],old.J))
            m[2],m[j] = 2,m[i]
            ow = tuple(m[k] for k in w)
            if len(old.rep(old.act(ow))) == len(w):
                parents.append(((i,j),text(ow)))
    return parents
print('Valid old minimal foldings of audited word:',folding_parents(U0),flush=True)

def grow(front):
    out = {}
    for v,p in front.items():
        for i in range(6):
            j = 4 if i==5 else i
            if old.h(p,j)<=0: continue
            assert new.h(v,i)>0
            b,a = new.s(v,i),old.s(p,j)
            o = tuple(sorted((0,1,3),key=lambda k:new.c(b,k)))
            pair = tuple(sorted((4,5),key=lambda k:new.c(b,k)))
            b,a = new.perm(b,o+pair),old.perm(a,o+(4,))
            assert out.setdefault(b,a)==a
    return out

def analyze(v):
    u = new.rep(v)
    L = len(u)
    K = np.array([0],dtype=np.int64)
    for i in reversed(u):
        d = new.h(K,i)
        c = new.c(K,i)+d
        assert np.all((c>=0)&(c<1024))
        K = np.union1d(K,K[d>0]+(d[d>0] << (10*i)))
    N = len(K)
    G = np.empty((N,6),dtype=np.int32)
    f = np.zeros(N,dtype=np.int32)
    for i in reversed(range(6)):
        t = new.s(K,i)
        a = np.searchsorted(K,t).clip(max=N-1)
        G[:,i] = np.where(K[a] == t,a,-1)
        f[t<K] = i
    p = G[np.arange(N),f]
    p[0] = 0
    assert min(p)>=0 and np.all(p[1:]<np.arange(1,N))
    h = (K!=0).astype(np.int32)
    t = p.copy()
    while t.any():
        h += h[t]
        t = t[t]
    levels = [np.flatnonzero(h==k) for k in range(L+1)]
    assert len(levels[-1])==1 and K[levels[-1][0]]==v
    # Ragged by length: D[k][i,j] is a coset reached by deletion j.
    local = np.empty(N,dtype=np.int32)
    for r in levels: local[r] = np.arange(len(r))
    D = [None]
    for k,r in enumerate(levels[1:],1):
        a = np.empty((len(r),k),dtype=np.int32)
        a[:,0] = p[r]
        if k>1:
            a[:,1:] = G[D[k-1][local[p[r]]], f[r,None]]
            assert a[:,1:].min()>=0
        D.append(a)
    q = h-L
    for a in D[1:]:
        q += np.bincount(a.ravel(),minlength=N).astype(np.int32)
    assert q.min()==0 and q[levels[-1][0]]==0
    live = q>0
    covered = np.zeros(N,dtype=bool)
    for k in range(L,0,-1):
        r,a = levels[k],D[k]
        live[a[live[r]]] = True
        b = a[q[r]>0]
        covered[b[h[b]==k-1]] = True
    eligible = (q==0)&live
    return K,h,levels,D,q,eligible,covered

def describe(v,data,ix):
    K,h,levels,D,q,eligible,covered = data
    u,x = new.rep(v),new.rep(int(K[ix]))
    xp = act(x)
    E = []
    for k in range(int(h[ix])+1,len(u)+1):
        for ri,j in zip(*np.nonzero(D[k]==ix)):
            b = levels[k][ri]
            y = new.rep(int(K[b]))
            if act(y[:j]+y[j+1:])==xp:
                E.append((text(y),k+5,int(len(u)+5+q[b])))
    z = next(new.rep(int(K[b])) for k in range(int(h[ix])+1,len(u)+1)
             for b in levels[k] if q[b]>0 and below(act(x+J),new.rep(int(K[b]))+J))
    det = [e for e in E if e[2]>len(u)+5]
    return u,x,z,E,det

def scan():
    front = {0:0}
    for _ in range(24): front = grow(front)
    jobs = sorted({new.canon(v) for v in front if new.c(v,4) and new.c(v,5)})
    assert len(jobs)==6392
    stats,H = Counter(),Counter()
    for n,v in enumerate(jobs,1):
        data = analyze(v)
        K,h,levels,D,q,eligible,covered = data
        stats.update(tops=1,starts=len(K),neutral=int((q==0).sum()),eligible=int(eligible.sum()))
        for a in np.flatnonzero(eligible & ~covered):
            u,x,z,E,det = describe(v,data,a)
            H[len(det),tuple(sorted(k-int(h[a])-5 for _,k,_ in det))] += 1
            if sum(H.values())<=18 or not det:
                print('COVERLESS',text(u),text(x),text(z),'detectors',det,
                      'all maximal neighbors',E,'folds',folding_parents(u),flush=True)
            if not det:
                dx,ups = full_audit(u,x,z)
                assert dx==len(u)+5 and all(e[-1]==dx for e in ups)
                print('COUNTEREXAMPLE',flush=True)
                return
        if n==2022:
            assert text(new.rep(v))=='345213421520324203521342'
            assert stats['eligible']==32768 and stats['starts']==24346814
            print('previous partial level reproduced',round(time.monotonic()-start,1),flush=True)
        if n%1000==0:
            print('level 24 through',n,'/',len(jobs),dict(stats),'coverless',dict(H),
                  'sec',round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>267:
            print('PARTIAL',n,text(new.rep(v)),dict(stats),dict(H),flush=True)
            return
    print('COMPLETE level 24',dict(stats),'coverless histogram',dict(H),
          'sec',round(time.monotonic()-start,1),flush=True)
scan()
```
