```python
from collections import Counter
from functools import cache
from itertools import permutations
import time
import numpy as np

start = time.monotonic()
def word(s): return tuple(map(int,s))
def text(w): return ''.join(map(str,w)) or 'e'
U0 = word('252342152342152342152032')
X0 = word('32452132052')
Z0 = word('3242352132052')

class Star:
    def __init__(self,n):
        self.n = n
        self.J = tuple(i for i in range(n) if i!=2)

    def c(self,v,i): return (v>>(10*i))&1023

    def h(self,v,i):
        return ((1+sum(self.c(v,j) for j in self.J)) if i==2 else
                self.c(v,2)) - 2*self.c(v,i)

    def s(self,v,i):
        d = self.h(v,i)
        c = self.c(v,i)+d
        if isinstance(v,np.ndarray):
            assert np.all((c>=0)&(c<1024))
        else:
            assert 0<=c<1024
        return v+(d<<(10*i))

    @cache
    def rep(self,v):
        if not v: return ()
        i = next(i for i in range(self.n) if self.h(v,i)<0)
        return (i,)+self.rep(self.s(v,i))

    def act(self,w):
        v = 0
        for i in reversed(w): v=self.s(v,i)
        return v

    def perm(self,v,o):
        return ((self.c(v,2)<<20)+sum(self.c(v,i)<<(10*j) for i,j in zip(o,self.J)))

    def canon(self,v):
        return self.perm(v,sorted(self.J,key=lambda i:self.c(v,i)))

    def leq(self,a,w):
        for i in w:
            if self.h(a,i)<0: a=self.s(a,i)
        return a==0

old,new = Star(5),Star(6)
J = new.J

def grow(front):
    out={}
    for v,p in front.items():
        for i in range(6):
            j=4 if i==5 else i
            if old.h(p,j)<=0: continue
            b,a=new.s(v,i),old.s(p,j)
            o=tuple(sorted((0,1,3),key=lambda k:new.c(b,k)))
            pair=tuple(sorted((4,5),key=lambda k:new.c(b,k)))
            b,a=new.perm(b,o+pair),old.perm(a,o+(4,))
            assert out.setdefault(b,a)==a
    return out

# Greedy subword-test automaton for all relabelings of the audited length-24
# minimum. It tests orbit comparability, NOT containment of a literal word.
orders=list(permutations(J))
P0=new.act(U0)
initial=sorted({new.perm(P0,o) for o in orders})
states=initial.copy()
index={v:k for k,v in enumerate(states)}
trans=[]
for v in states:
    row=[]
    for i in range(6):
        a=new.s(v,i) if new.h(v,i)<0 else v
        if a not in index:
            index[a]=len(states)
            states.append(a)
        row.append(index[a])
    trans.append(row)
T=np.array(trans,dtype=np.int32)
def above(jobs):
    good=[]
    for k in range(0,len(jobs),1024):
        block=jobs[k:k+1024]
        words=np.array([new.rep(v) for v in block],dtype=np.int8)
        q=np.broadcast_to(np.arange(len(initial),dtype=np.int32),(len(block),len(initial)))
        for i in words.T:
            q=T[q,i[:,None]]
        good.extend(v for v,keep in zip(block,(q==index[0]).any(axis=1)) if keep)
    return good

def data(v):
    u=new.rep(v)
    L=len(u)
    K=np.array([0],dtype=np.int64)
    for i in reversed(u):
        d=new.h(K,i)
        a=K[d>0]
        K=np.union1d(K,new.s(a,i))
    N=len(K)
    G=np.empty((N,6),dtype=np.int32)
    f=np.zeros(N,dtype=np.int32)
    for i in reversed(range(6)):
        t=new.s(K,i)
        a=np.searchsorted(K,t).clip(max=N-1)
        G[:,i]=np.where(K[a]==t,a,-1)
        f[t<K]=i
    p=G[np.arange(N),f]
    p[0]=0
    assert np.all(p[1:]>=0) and np.all(p[1:]<np.arange(1,N))
    h=(K!=0).astype(np.int32)
    t=p.copy()
    while t.any():
        h+=h[t]
        t=t[t]
    levels=[np.flatnonzero(h==k) for k in range(L+1)]
    assert np.array_equal(K[levels[-1]],[v])
    local=np.empty(N,dtype=np.int32)
    for r in levels: local[r]=np.arange(len(r))
    D=[None]
    for k,r in enumerate(levels[1:],1):
        a=np.empty((len(r),k),dtype=np.int32)
        a[:,0]=p[r]
        if k>1:
            a[:,1:]=G[D[-1][local[p[r]]],f[r,None]]
            assert a[:,1:].min()>=0
        D.append(a)
    q=h-L
    for a in D[1:]:
        q+=np.bincount(a.ravel(),minlength=N).astype(np.int32)
    assert q.min()==0 and q[levels[-1][0]]==0
    live=q>0
    covered=np.zeros(N,dtype=bool)
    for k in range(L,0,-1):
        r,a=levels[k],D[k]
        live[a[live[r]]]=True
        b=a[q[r]>0]
        # A quotient deletion with length drop one is reduced and minimal;
        # hence this tests genuine maximal-to-maximal covers.
        covered[b[h[b]==k-1]]=True
    return K,h,levels,D,q,(q==0)&live,covered

rho=(1,)*6
def step(i,p):
    a=list(p)
    for j in (J if i==2 else (2,)): a[j]+=p[i]
    a[i]=-p[i]
    return tuple(a)

def act(w,p=rho):
    for i in reversed(w): p=step(i,p)
    return p

def below(p,w):
    for i in w:
        if p[i]<0: p=step(i,p)
    return p==rho

def reduce(p):
    u=[]
    while p!=rho:
        i=next(i for i in range(6) if p[i]<0)
        u.append(i)
        p=step(i,p)
    return tuple(u)

def root_step(i,r):
    a=list(r)
    a[i]=(sum(r[j] for j in J) if i==2 else r[2])-r[i]
    return tuple(a)

def certificate(v,ds,a):
    K,h,levels,D,q,elig,cov=ds
    u,x=new.rep(v),new.rep(int(K[a]))
    E=[]
    for k in range(len(x)+1,len(u)+1):
        for ri,j in zip(*np.nonzero(D[k]==a)):
            b=levels[k][ri]
            y=new.rep(int(K[b]))
            if act(y[:j]+y[j+1:])==act(x):
                root=tuple(int(i==y[j]) for i in range(6))
                for i in reversed(y[:j]): root=root_step(i,root)
                E.append((root,text(y),k+5,int(len(u)+5+q[b])))
    z=next(new.rep(int(K[b])) for k in range(len(x)+1,len(u)+1)
           for b in levels[k] if q[b]>0 and new.leq(int(K[a]),new.rep(int(K[b]))))
    iz=int(np.searchsorted(K,new.act(z)))
    L=len(u)+5
    return u,x,z,L+int(q[iz]),E

def audit(u,x,z,E):
    W=u+J
    labels=set()
    for k,i in enumerate(W):
        B={tuple(int(j==i) for j in range(6))}
        for j in reversed(W[:k]): B|={root_step(j,r) for r in B}
        labels.update(r if max(r)>0 else tuple(-c for c in r) for r in B)
    roots=[(r,tuple(2*r[i]-(sum(r[j] for j in J) if i==2 else r[2])
                    for i in range(6))) for r in sorted(labels)]
    def incident(p):
        for r,Ar in roots:
            m=sum(a*b for a,b in zip(p,r))
            t=tuple(a-m*b for a,b in zip(p,Ar))
            if below(t,W): yield r,t
    assert below(act(x+J),z+J) and below(act(z+J),W)
    N=list(incident(act(x+J)))
    F=[]
    for r,t in N:
        y=reduce(t)
        if len(y)<=len(x)+5: continue
        if all(act(y[::-1])[i]<0 for i in J):
            F.append((r,text(reduce(act(y,act(J)))),len(y),sum(1 for _ in incident(t))))
    assert sorted(E)==sorted(F)
    print('DIRECT UNRESTRICTED AUDIT',
          {'length_top':len(W),'degree_x':len(N),'degree_z':sum(1 for _ in incident(act(z+J))),
           'number_of_roots_tested':len(roots),'all_up_maximal':F},flush=True)
    return len(N)

def experiment():
    front={0:0}
    total,H=Counter(),Counter()
    for depth in range(1,32):
        front=grow(front)
        if depth<24: continue
        whole=sorted({new.canon(v) for v in front if new.c(v,4) and new.c(v,5)})
        jobs=above(whole)
        print('depth',depth,'proper-split top orbits',len(whole),'above audited near miss',
              len(jobs),'seconds',round(time.monotonic()-start,1),flush=True)
        s,B=Counter(),Counter()
        for n,v in enumerate(jobs,1):
            ds=data(v)
            K,h,levels,D,q,eligible,cov=ds
            s.update(tops=1,starts=len(K),neutral=int((q==0).sum()),eligible=int(eligible.sum()))
            for a in np.flatnonzero(eligible&~cov):
                u,x,z,dz,E=certificate(v,ds,a)
                L=len(u)+5
                dist=tuple(sorted(k-(len(x)+5) for _,_,k,d in E if d>L))
                B[dist]+=1
                if not H[dist] and B[dist]==1 or not dist:
                    print('COVERLESS: w,x,z before 01345',*(text(t) for t in (u,x,z)),
                          'length w,degree x,degree z',L,L,dz,'all maximal neighbors',E,flush=True)
                if not dist:
                    assert audit(u,x,z,E)==L
                    print('COUNTEREXAMPLE',flush=True)
                    return
            if time.monotonic()-start>257:
                print('PARTIAL depth',depth,n,'of',len(jobs),'last',text(new.rep(v)),
                      dict(s),dict(B),'earlier completed levels',dict(total),dict(H),flush=True)
                return
        total.update(s); H.update(B)
        print('COMPLETE',depth,dict(s),'coverless detector gains',dict(B),
              'cumulative',dict(total),dict(H),flush=True)
experiment()
```
