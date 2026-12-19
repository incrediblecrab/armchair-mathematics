```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

def points(s):
    if s == 1:
        v = np.eye(5, dtype=np.int16)
        return np.vstack((v, 1-v, [1,1,0,0,0], [0,0,1,1,0])).astype(np.int16)
    v = np.array([[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],
                  [1,1,1,1],[0,0,0,0],[1,1,0,0]], np.int16)
    return np.vstack((np.c_[v,np.zeros(7,int)],np.c_[1-v,np.ones(7,int)])).astype(np.int16)

key6 = 6**np.arange(5,dtype=np.int64)

@lru_cache(None)
def profiles(q,s):
    m=q-1
    def lifts(x):
        r=x%q
        return (r,r-q) if r else (0,)
    def gen():
        if s==1:
            for y in range(5*m+1):
                for z in range(q):
                    t=(-3*y-z)%q
                    ext=(z,z,t,t,0)
                    for d in product(*(lifts(-y-x) for x in ext)):
                        if sum(d)==5*q-2*y-z-t:
                            yield d,y,(z,t),tuple((y+x+b)//q for x,b in zip(d,ext))
        else:
            for a,b in product(range(q),repeat=2):
                for d in product(*(lifts(x) for x in (-a-b,-a-b,-a,-a,a,3*a+b,b))):
                    if (sum(d)-q)%(2*q): continue
                    y=(5*q-sum(d))//2
                    if 0<=y<=5*q:
                        h=tuple((y+d[i]+d[4]+(d[6] if i<2 else 0))//q for i in range(4))
                        yield d,y,(),h+(y//q,)
    rows=[]
    for d,y,e,h in gen():
        p=tuple(max(x,0) for x in d)
        b=tuple(max(-x,0) for x in d)
        r=y-sum(b)
        if 0<=r<=sum(m-abs(x) for x in d):
            rows.append((p,b,r,e,sum(x*6**j for j,x in enumerate(h))))
    rows.sort(key=lambda t:max(t[0]+t[1]+t[3]))
    return tuple(np.array(v,np.int16) for v in zip(*rows))

def fits(c,rows):
    P,B,R,E,K=rows
    n=P.shape[1]
    A,U,ext=np.split(np.array(c,np.int16),[n,2*n])
    room=np.minimum(A-P,U-B)
    return (room.min(axis=1)>=0)&(room.sum(axis=1)>=R)&(E<=ext).all(axis=1)

def oracle(q,s,root=None,keys=None):
    rows=profiles(q,s)
    if root is not None:
        ok=fits(root,rows)&np.isin(rows[-1],list(keys))
        rows=tuple(v[ok] for v in rows)
    P,B,R,E,K=rows; pts=points(s); n=P.shape[1]
    @lru_cache(maxsize=6000)
    def w(c):
        if sum(c)<5*q: return None
        start=0
        for end in (12,96,512,len(R)):
            end=min(end,len(R))
            if end<=start: continue
            sl=slice(start,end)
            ix=np.flatnonzero(fits(c,tuple(v[sl] for v in rows)))
            if ix.size:
                i=start+int(ix[0])
                room=np.minimum(np.array(c[:n])-P[i],np.array(c[n:2*n])-B[i]).tolist()
                g=[0]*n
                for _ in range(int(R[i])):
                    j=max(range(n),key=lambda j:room[j]-g[j])
                    g[j]+=1
                u=tuple(map(int,np.r_[P[i]+g,B[i]+g,E[i]]))
                h=np.array(u)@pts
                assert sum(u)==5*q and all(0<=x<=v for x,v in zip(u,c))
                assert not any(h%q) and int((h//q)@key6)==int(K[i])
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

def base(s):
    if s==1: return [(7,)*10+(0,0)]
    # Reconstruct the templates from the exhaustive q=8 band computation.
    w=oracle(8,s); ans=set(); masks=set()
    for H in combinations(range(14),10):
        flag=tuple(int(i in H) for i in range(14)); k=min(orbit(flag,s))
        if k in masks: continue
        masks.add(k)
        low=tuple(6*x for x in flag)
        if w(low) is not None: continue
        stack=[tuple(7 if x else 1 for x in flag)]; seen=set()
        while stack:
            c=stack.pop()
            if c in seen or sum(c)<67: continue
            seen.add(c); u=w(c)
            if u is None:
                if all(w(c[:i]+(x+1,)+c[i+1:]) is not None
                       for i,x in enumerate(c) if x<7):
                    ans.add(min(orbit(c,s)))
            else:
                for i,x in enumerate(u):
                    if x>low[i]: stack.append(c[:i]+(x-1,)+c[i+1:])
    assert Counter(80-sum(c) for c in ans)=={10:8,12:6}
    return sorted(ans)

@lru_cache(None)
def choices(d):
    return np.ascontiguousarray(np.indices((d+1,)*5,dtype=np.int16).reshape(5,-1).T)

@lru_cache(None)
def slope_table(s,H,d):
    # Meet in the middle for a slope l/d supported on the ten high entries:
    # sum(l)=5d, 0<=l_i<=d, and sum(l_i g_i)=d*h over the integers.
    G=points(s)[list(H)]; U=choices(d); size=U.sum(axis=1)
    left=U@G[:5]; right=U@G[5:]
    pw=d**np.arange(5,dtype=np.int64); stride=5*d+1
    lk=((left%d)@pw)*stride+size
    rk=(((-right)%d)@pw)*stride+(5*d-size)
    order=np.argsort(lk); sk=lk[order]
    lo=np.searchsorted(sk,rk); hi=np.searchsorted(sk,rk,side="right")
    lc=left@key6; rc=right@key6
    out={}
    for j in np.flatnonzero(hi>lo):
        for i in order[lo[j]:hi[j]]:
            k=int((lc[i]+rc[j])//d)
            if k not in out:
                l=np.r_[U[i],U[j]]
                h=l@G
                assert l.sum()==5*d and not any(h%d) and int((h//d)@key6)==k
                assert np.all((0<=l)&(l<=d))
                out[k]=tuple(map(int,l))
    return out

def high(c): return tuple(i for i,x in enumerate(c) if x>=4)
def at(c,q): return tuple(x+q-8 if x>=4 else x for x in c)

def certify(s,Q,templates,d):
    D=len(templates[0]); threshold=10*Q-D+1
    labelled=set().union(*(orbit(c,s) for c in templates))
    stats=Counter(); failed=[]
    for parent in templates:
        H=high(parent); assert len(H)==10
        root=tuple(2*x+1 for x in at(parent,Q//2))
        targets=[at(t,Q) for t in labelled if high(t)==H]
        # At exponent q=Q+delta in the same residue class mod d, subtract
        # delta from the ten high capacities. The normalized capacities are
        # nonnegative throughout the band, since root slack is constant.
        assert all(root[i] >= sum(root)-threshold for i in H)
        slopes=slope_table(s,H,d)
        w=oracle(Q,s,root,slopes)
        stack=[root]; seen=set()
        while stack:
            c=stack.pop()
            if c in seen or sum(c)<threshold: continue
            seen.add(c)
            if any(all(x<=y for x,y in zip(c,t)) for t in targets):
                stats["template leaves"]+=1
                continue
            u=w(c)
            if u is None:
                failed.append((parent,c)); break
            # At q, u+(delta/d)*l still fits and has length 5q and sum q*h.
            h=np.array(u)@points(s)//Q
            l=slopes[int(h@key6)]
            assert np.array_equal(np.array(l)@points(s)[list(H)],d*h)
            stats["extendible witness cuts"]+=1
            for i,x in enumerate(u):
                if x and sum(c)-c[i]+x-1>=threshold:
                    stack.append(c[:i]+(x-1,)+c[i+1:])
    print("support",s,"anchor",Q,"slope denominator",d,
          "labelled templates",len(labelled),dict(stats),
          "failed roots",len(failed),"first",failed[:1],flush=True)
    return not failed

for s in (1,2):
    ts=base(s)
    closed=[]
    for anchor in (16,32):
        ok=False
        for Q in ((16,64) if anchor==16 else (32,)):
            for d in (6,12):
                if certify(s,Q,ts,d):
                    closed.append((Q,d)); ok=True; break
            if ok: break
    print("support",s,"successful residue-class anchors",closed,
          "all dyadic exponents covered using checked bases:",len(closed)==2,flush=True)
```
