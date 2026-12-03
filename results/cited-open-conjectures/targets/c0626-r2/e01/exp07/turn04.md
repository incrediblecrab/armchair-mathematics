```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def points(s):
    if s == 1:
        v = np.eye(5, dtype=int)
        return np.vstack((v, 1-v, [1,1,0,0,0], [0,0,1,1,0]))
    v = np.vstack((np.eye(4,dtype=int), np.ones(4,int), np.zeros(4,int), [1,1,0,0]))
    return np.vstack((np.column_stack((v,np.zeros(7,int))),
                      np.column_stack((1-v,np.ones(7,int)))))

def data(q,s):
    n = 5 if s == 1 else 7
    m = q-1
    def lifts(x):
        r=x%q
        return (r,r-q) if r else (0,)
    def profiles():
        if s == 1:
            for y in range(5*m+1):
                for z in range(q):
                    t=(-3*y-z)%q
                    ex=(z,z,t,t,0)
                    for d in product(*(lifts(-y-x) for x in ex)):
                        if sum(d)==5*q-2*y-z-t:
                            yield d,y,(z,t),tuple((y+x+b)//q for x,b in zip(d,ex))
        else:
            for a,b in product(range(q),repeat=2):
                for d in product(*(lifts(x) for x in (-a-b,-a-b,-a,-a,a,3*a+b,b))):
                    if (sum(d)-q)%(2*q): continue
                    y=(5*q-sum(d))//2
                    if not 0<=y<=5*q: continue
                    h=tuple((y+d[i]+d[4]+(d[6] if i<2 else 0))//q for i in range(4))
                    yield d,y,(),h+(y//q,)
    rows=[]
    for d,y,e,h in profiles():
        p=tuple(max(x,0) for x in d)
        b=tuple(max(-x,0) for x in d)
        r=y-sum(b)
        if 0<=r<=sum(m-abs(x) for x in d):
            rows.append((p,b,r,e,sum(x*6**i for i,x in enumerate(h))))
    rows.sort(key=lambda t:max(t[0]+t[1]+t[3]))
    return tuple(np.array(v,np.int32) for v in zip(*rows))

def oracle(q,s,rows,allowed=None):
    if allowed is not None:
        ok=np.isin(rows[-1],list(allowed))
        rows=tuple(v[ok] for v in rows)
    P,B,R,E,K=rows
    n=P.shape[1]; pts=points(s)
    @lru_cache(maxsize=6000)
    def w(c):
        if sum(c)<5*q: return None
        A,U,ext=np.split(np.array(c,np.int32),[n,2*n])
        start=0
        for end in (12,96,512,len(R)):
            end=min(end,len(R))
            if end<=start: continue
            sl=slice(start,end)
            room=np.minimum(A-P[sl],U-B[sl])
            ids=np.flatnonzero((room.min(axis=1)>=0)&(room.sum(axis=1)>=R[sl])
                               &(E[sl]<=ext).all(axis=1))
            if ids.size:
                k=int(ids[0]); i=start+k; rr=room[k].tolist(); g=[0]*n
                for _ in range(int(R[i])):
                    j=max(range(n),key=lambda j:rr[j]-g[j])
                    g[j]+=1
                u=tuple(map(int,np.r_[P[i]+g,B[i]+g,E[i]]))
                h=np.array(u)@pts
                assert sum(u)==5*q and all(0<=x<=v for x,v in zip(u,c))
                assert not any(h%q) and sum(int(x)*6**j for j,x in enumerate(h//q))==K[i]
                return u
            start=end
        return None
    return w

def orbit(c,s):
    if s==1: return {c}
    out=set()
    for a,b,f in product((0,1),repeat=3):
        p=[a,1-a,2+b,3-b,4,5,6]
        out.add(tuple(c[i+7*j] for j in (f,1-f) for i in p))
    return out

def base_templates(s):
    if s==1: return [(7,)*10+(0,0)]
    # Previous exhaustive base found ten high entries in every maximal
    # bad box in the closed band, all high >=6 and all low <=1.
    D=14; w=oracle(8,s,data(8,s)); ans=set(); masks=set()
    for H in combinations(range(D),10):
        H=set(H); flag=tuple(int(i in H) for i in range(D))
        canon=min(orbit(flag,s))
        if canon in masks: continue
        masks.add(canon)
        floor=tuple(6*x for x in flag)
        if w(floor) is not None: continue
        stack=[tuple(7 if x else 1 for x in flag)]; seen=set()
        while stack:
            c=stack.pop()
            if c in seen or sum(c)<67: continue
            seen.add(c)
            u=w(c)
            if u is None:
                if all(w(c[:i]+(x+1,)+c[i+1:]) is not None
                       for i,x in enumerate(c) if x<7):
                    ans.add(min(orbit(c,s)))
            else:
                for i,x in enumerate(u):
                    if x>floor[i]: stack.append(c[:i]+(x-1,)+c[i+1:])
    hist=Counter(80-sum(c) for c in ans)
    assert hist=={10:8,12:6},hist
    return sorted(ans)

# A slope l/2 is supported entirely on the ten growing capacities.
# Matching carry h means u+(q-32)*l/2 is a genuine witness at EVERY
# dyadic q>=32 when u is the anchor witness, not just at a sample q.
slopes=np.array([v for v in product(range(3),repeat=10) if sum(v)==10],dtype=np.int16)
def slope_keys(H,s):
    sums=slopes@points(s)[list(H)]
    h=sums[(sums%2==0).all(axis=1)]//2
    return set(map(int,h@np.array([6**i for i in range(5)])))

def universal(s,templates):
    Q=32; D=12 if s==1 else 14; threshold=10*Q-D+1
    rows=data(Q,s)
    def high(c): return tuple(i for i,x in enumerate(c) if x>=4)
    def at(c,q): return tuple(x+q-8 if x>=4 else x for x in c)
    alltemplates=set().union(*(orbit(c,s) for c in templates))
    print("support",s,"base orbits",len(templates),"labelled",len(alltemplates),flush=True)
    stats=Counter(); failures=[]
    @lru_cache(None)
    def make_w(H):
        return oracle(Q,s,rows,slope_keys(H,s))
    for parent in templates:
        H=high(parent); assert len(H)==10
        targets=[at(c,Q) for c in alltemplates if high(c)==H]
        # Floor-halving a bad q-box yields a bad (q/2)-box; it also
        # preserves sum(c)>=10q-D+1 as a band at the smaller scale.
        root=tuple(2*x+1 for x in at(parent,Q//2))
        w=make_w(H); stack=[root]; seen=set()
        while stack:
            c=stack.pop()
            if c in seen or sum(c)<threshold: continue
            seen.add(c); stats["boxes"]+=1
            if any(all(x<=y for x,y in zip(c,t)) for t in targets):
                stats["template leaves"]+=1
                continue
            u=w(c)
            if u is None:
                failures.append((parent,c))
                break
            stats["slope-certified cuts"]+=1
            for i,x in enumerate(u):
                if x and sum(c)-c[i]+x-1>=threshold:
                    stack.append(c[:i]+(x-1,)+c[i+1:])
    print("support",s,"parametric induction",dict(stats),
          "failed roots",len(failures),"first failure",failures[:1],flush=True)

for s in (1,2):
    universal(s,base_templates(s))
```
