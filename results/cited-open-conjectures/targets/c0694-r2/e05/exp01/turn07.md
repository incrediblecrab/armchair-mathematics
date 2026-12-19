```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial, prod
import numpy as np

@lru_cache(None)
def parts(n, cap=16):
    return ((),) if not n else tuple((a,)+p for a in range(min(n,cap),0,-1) for p in parts(n-a,a))

def weak(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for d in weak(n-i,k-1):
                yield (i,)+d

def z(p):
    return prod(a**v*factorial(v) for a,v in Counter(p).items())

class OrbitSystem:
    def __init__(self,lens):
        k=sum(lens); m=16-k
        self.B=B=[(d,p) for n in range(m+1) for d in weak(n,k) for p in parts(m-n)]
        self.di=di={b:i for i,b in enumerate(B)}
        S=list(permutations(range(k))); si={s:i for i,s in enumerate(S)}
        K=[]
        for sh in product(*(range(v) for v in lens)):
            r=[]
            for l,a in zip(lens,sh):
                q=len(r); r.extend(q+(i+a)%l for i in range(l))
            K.append((r,[r.index(i) for i in range(k)]))
        sm=np.array([[si[tuple(r[s[i]] for i in u)] for s in S] for r,u in K])
        dm=np.array([[di[(tuple(d[i] for i in u),p)] for d,p in B] for r,u in K],dtype=np.int32)
        self.raw=np.full((len(S),len(B)),-1,np.int32)
        self.sw=list(combinations(range(k),2))
        def swap(s,i,j):
            t=list(s); t[i],t[j]=t[j],t[i]; return tuple(t)
        self.snext=np.array([[h]+[si[swap(s,i,j)] for i,j in self.sw] for h,s in enumerate(S)],np.int32)
        rs=[]; rd=[]; size=[]; parity=[]; lo=0
        sz=np.array([factorial(m)//z(p) for d,p in B],np.int64)
        par=np.array([(m-len(p))%2 for d,p in B],np.uint8)
        for h,s in enumerate(S):
            if self.raw[h,0]>=0: continue
            stab=sm[:,h]==h
            rep,idx,num=np.unique(dm[stab].min(0),return_inverse=True,return_counts=True)
            oi=(idx+lo).astype(np.int32)
            for a in range(len(K)): self.raw[sm[a,h],dm[a]]=oi
            rs.append(np.full(len(rep),h,np.int32)); rd.append(rep)
            size.append(sz[rep]*num*(len(K)//int(stab.sum())))
            parity.append(par[rep]^(sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2))
            lo+=len(rep)
        self.rs=np.concatenate(rs); self.rd=np.concatenate(rd)
        self.size=np.concatenate(size); self.par=np.concatenate(parity)
        v=di[((0,)*k,(1,)*m)]
        self.id=int(self.raw[0,v])
        c=[]
        for l in lens:
            q=len(c); c.extend(q+(i+1)%l for i in range(l))
        self.c=int(self.raw[si[tuple(c)],v])
        self.moves=lru_cache(None)(self._moves)
        assert all(self.size[self.par==b].sum()==factorial(16)//2 for b in (0,1))
    def _moves(self,v):
        d,p=self.B[v]; f=Counter()
        def add(d,p,s,w):
            f[s,self.di[tuple(d),tuple(sorted(p,reverse=True))]]+=w
        for i,g in enumerate(d):
            for a in range(1,g+1):
                h=list(d); h[i]-=a
                add(h,p+(a,),0,g+1-a)
            for l,num in Counter(p).items():
                h=list(d); h[i]+=l; q=list(p); q.remove(l)
                add(h,q,0,(g+1)*l*num)
        for s,(i,j) in enumerate(self.sw,1):
            for a in range(d[i]+1):
                for b in range(d[j]+1):
                    h=list(d); h[i]=a+d[j]-b; h[j]=b+d[i]-a
                    add(h,p,s,1)
        for i,l in enumerate(p):
            for a in range(1,l//2+1):
                add(d,p[:i]+p[i+1:]+(a,l-a),0,l if 2*a!=l else l//2)
            for j in range(i):
                add(d,p[:j]+p[j+1:i]+p[i+1:]+(l+p[j],),0,l*p[j])
        assert sum(f.values())==120
        return np.array([(a,b,w) for (a,b),w in f.items()],dtype=np.int32).T.copy()
    def nbr(self,u):
        a,b,w=self.moves(int(self.rd[u]))
        f=Counter()
        for v,h in zip(self.raw[self.snext[self.rs[u],a],b],w): f[int(v)]+=int(h)
        return f
    def row(self,d):
        a={}
        for f,w in self.nbr(d).items():
            a[f],r=divmod(w*int(self.size[d]),int(self.size[f]))
            assert r==0 and 1<=a[f]<=120
        return a

def test(O,p,ds,bad,pins):
    rows=[]; rhs=[]; incidence=defaultdict(set)
    for d in ds:
        a=O.row(int(d))
        assert all(int(O.size[f])%p or w%p==0 for f,w in a.items())
        r=(int(O.size[d])-sum(a.get(f,0) for f in pins))%p
        a={f:w%p for f,w in a.items() if w%p and f not in bad and f not in pins}
        h=len(rows); rows.append(a); rhs.append(r)
        for f in a: incidence[f].add(h)
    # A variable occurring in only one remaining row can always solve that row.
    q=deque(f for f,h in incidence.items() if len(h)==1)
    live=set(range(len(rows)))
    while q:
        f=q.popleft()
        if len(incidence[f])!=1: continue
        h=next(iter(incidence[f])); live.remove(h)
        for j in rows[h]:
            incidence[j].remove(h)
            if len(incidence[j])==1: q.append(j)
    order=sorted(live,key=lambda h:(len(rows[h]),h))
    piv={}; fail=None
    for h in order:
        a=rows[h].copy(); b=rhs[h]
        while a:
            j=min(a,key=lambda f:(len(incidence[f]),f))
            if j not in piv:
                inv=pow(a[j],-1,p)
                piv[j]=({f:(w*inv)%p for f,w in a.items()},b*inv%p)
                break
            u,v=piv[j]; t=a[j]
            for f,w in u.items():
                x=(a.get(f,0)-t*w)%p
                if x: a[f]=x
                else: a.pop(f,None)
            b=(b-t*v)%p
        else:
            if b: fail=(int(ds[h]),b); break
    return len(live),len(rows)-len(live)+len(piv),fail

for lens in [(5,), (4,2)]:
    O=OrbitSystem(lens); pins={O.id,O.c}
    bad={f for u in pins for d in O.nbr(u) for f in O.nbr(d)}-pins
    print("branch",lens,"orbit numbers",np.bincount(O.par).tolist(),"forbidden",len(bad),flush=True)
    for p in (2,3,5,7,11):
        unit=O.size%p!=0
        ds=np.flatnonzero(unit & (O.par==1))
        nc=np.count_nonzero(unit & (O.par==0))
        n=len(ds)
        # Each chosen row involves only unit columns after reduction, without
        # assuming that E itself is stable under ANY centralizer element.
        if n>3500:
            ds=ds[np.lexsort((ds,O.size[ds]))[:3500]]
        core,rank,fail=test(O,p,ds,bad,pins)
        print(" p",p,"unit rows/cols",n,nc,"tested",len(ds),
              "unpeeled rows",core,"elimination rank",rank,
              "first inconsistent row and residue",fail,flush=True)
```
