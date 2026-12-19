```python
from pathlib import Path
import sys, time
sys.path.insert(0, str(Path.cwd()))
print("prior artifacts:", sorted(p.name for p in Path.cwd().glob("six*")), flush=True)

# Rebuild the degree detectors directly on (top letter, distinguished
# target-mask bit). This avoids determinizing a fivefold cover composition.
src = r'''
from functools import lru_cache
from collections import Counter
from array import array
import numpy as np
import hashlib, time

txt = ("","a","ba","c","bc","cbc")
fac = (0,1,1,2,2,2)
e = (0,)   # block tokens followed by the terminal b exponent
def local(f,u):
    sign,off = 1,0
    for s in u:
        off = (off + sign*(s!='b')) % (3 if f==1 else 4)
        sign = -sign
    return sign,off
inv = {(f,local(f,txt[h]+'b'*b)):(h,b)
       for f,hs in ((1,(0,1,2)),(2,(0,3,4,5)))
       for h in hs for b in (0,1)}
@lru_cache(None)
def mul(p,s):
    if s=='b': return p[:-1]+(1-p[-1],)
    f = 1 if s=='a' else 2
    h = p[-2] if len(p)>1 and fac[p[-2]]==f else 0
    t,b = inv[f,local(f,txt[h]+'b'*p[-1]+s)]
    return (p[:-2] if h else p[:-1]) + ((t,) if t else ()) + (b,)
@lru_cache(None)
def spell(p): return ''.join(txt[h] for h in p[:-1])+'b'*p[-1]
def length(p): return len(spell(p))
def evaluate(u):
    p=e
    for s in u: p=mul(p,s)
    return p
def cone(p): return (p[-2] if len(p)>1 else 0)*2+p[-1]
def rep(c): return (c//2,c%2) if c>=2 else (c%2,)
asc={}
for c in range(12):
    for s in 'abc':
        p=rep(c); v=mul(p,s)
        asc[c,s]=cone(v) if length(v)>length(p) else -1
# Unique reduced top word obtained by repeatedly removing the least
# right descent. A target mask is unique by the rightmost-subword rule:
# its prefix must have an ascent at each top letter, even when skipping.
topstep={(c,s):v if v>=0 and all(asc[v,t]>=0 for t in 'abc' if t<s) else -1
         for (c,s),v in asc.items()}

@lru_cache(None)
def strip(X,D):
    i=0
    while i<min(len(X),len(D))-1 and X[i]==D[i]: i+=1
    return X[i:],D[i:]

@lru_cache(None)
def cost_to_edge(D,h):
    # Minimum number of length-decreasing steps on a path from D to
    # either endpoint of the Bass-Serre separator h<b>.
    return min((length(D)+length(evaluate((txt[h]+'b'*b)[::-1]+spell(D)))
                -len(txt[h])-b)//2 for b in (0,1))

@lru_cache(None)
def can_reach_edge_geodesically(X,h):
    return any(length(X)+length(evaluate(spell(X)[::-1]+txt[h]+'b'*b))
               ==len(txt[h])+b for b in (0,1))

def feasible(X,D,r):
    if r<0: return False
    if len(X)>=3:
        # The first block of X is now permanent on any geodesic
        # continuation. D has no such first block (strip removed it).
        return cost_to_edge(D,X[0])<=r
    if len(X)==2 and len(D)>=2:
        if fac[X[0]]!=fac[D[0]]: return cost_to_edge(D,0)<=r
        if len(D)>=3 and not can_reach_edge_geodesically(X,D[0]):
            return cost_to_edge(D,D[0])<=r
    return True

def minimize(T,F,s):
    T=np.asarray(T,dtype=np.int32); F=np.asarray(F,dtype=np.int32)
    _,c=np.unique(F,return_inverse=True)
    c=c.astype(np.int32).reshape(-1)
    while True:
        _,p,nc=np.unique(np.column_stack((c,c[T])),axis=0,
                         return_index=True,return_inverse=True)
        nc=nc.astype(np.int32).reshape(-1)
        if len(p)==1+int(c.max()): break
        c=nc
    return nc[T[p]],F[p],int(nc[s])
def save(name,D):
    T,F,s=D
    np.savez_compressed(name,T=T,F=F,s=s)
def load(name):
    with np.load(name+'.npz') as f: return f['T'],f['F'],int(f['s'])
def dead(D):
    T,F,s=D
    a=np.flatnonzero((F==0)&np.all(T==np.arange(len(F))[:,None],axis=1))
    assert len(a)==1
    return int(a[0])

# Decorated input: top letter, X bit, Y action (omit, keep, mark).
# Y is a distinguished reduced subword of w; D is Y minus its one
# marked letter, evaluated as a group element, not as a reduced word.
# Stripping the same literal block prefix from X and D is exact left
# cancellation; each later multiplication takes place in the group.
def primitive(k,limit=220000):
    states=[None,(0,0,0,0,e,e)]; ids={v:i for i,v in enumerate(states)}
    rows=array('i'); F=[]
    for st in states:
        row=[0]*18
        if st is None: F.append(0); rows.extend(row); continue
        i,j,marked,y,X,D=st
        F.append(int(i==k and marked and X==D))
        for si,s in enumerate('abc'):
            yy=asc[y,s]
            if yy<0: continue
            for b in (0,1):
                ni=i+1-b
                if ni>k: continue
                XX=mul(X,s) if b else X
                if b and length(XX)<length(X): continue
                for a in range(3):
                    if a==2 and marked: continue
                    m=int(marked or a==2)
                    nj=j+(a!=1)
                    if nj+1-m>k: continue
                    DD=mul(D,s) if a==1 else D
                    U,V=strip(XX,DD)
                    # i,j count omissions in X,D. At equality the
                    # total number of D descents is (k-j_final)/2.
                    loss=ni-nj+length(U)-length(V)
                    assert loss>=0 and loss%2==0
                    r=(k-nj-1+m-loss)//2
                    if not feasible(U,V,r): continue
                    key=(ni,nj,m,yy if a else y,U,V)
                    v=ids.get(key)
                    if v is None:
                        v=ids[key]=len(states); states.append(key)
                    row[(si*2+b)*3+a]=v
        rows.extend(row)
        if len(states)>limit: raise RuntimeError(("primitive state limit",k,len(F),len(states)))
    T=np.frombuffer(rows,dtype=np.int32).reshape(-1,18)
    print("decorated raw",k,len(F),flush=True)
    return minimize(T,F,1)

def detector(k,N,limit=180000):
    T,F,s=N; d=dead(N); cap=k+1
    arcs=[[tuple(int(v) for v in row[3*a:3*a+3] if v!=d)
           for a in range(6)] for row in T]
    @lru_cache(maxsize=60000)
    def advance(S,a):
        acc={}
        for u,n in S:
            for v in arcs[u][a]:
                acc[v]=min(cap,acc.get(v,0)+n)
        return tuple(sorted(acc.items()))
    states=[None,(0,0,0,((s,1),))]; ids={v:i for i,v in enumerate(states)}
    rows=array('i'); outputs=[]
    for st in states:
        row=[0]*6
        if st is None: outputs.append(0); rows.extend(row); continue
        w,x,i,S=st
        n=min(cap,sum(c for v,c in S if F[v])) if i==k else 0
        assert i!=k or n>=k,("undercount",k,st,n)
        outputs.append(n)
        for si,sym in enumerate('abc'):
            ww=topstep[w,sym]; xx=asc[x,sym]
            if ww<0 or xx<0: continue
            for b in (0,1):
                ni=i+1-b
                if ni>k: continue
                a=si*2+b
                key=(ww,xx if b else x,ni,advance(S,a))
                v=ids.get(key)
                if v is None:
                    v=ids[key]=len(states); states.append(key)
                row[a]=v
        rows.extend(row)
        if len(states)>limit: raise RuntimeError(("count state limit",k,len(outputs),len(states)))
    print("weighted raw",k,len(outputs),flush=True)
    return minimize(np.frombuffer(rows,dtype=np.int32).reshape(-1,6),outputs,1)
'''
Path('six_masks.py').write_text(src)
exec(src)
start=time.monotonic()
for k in (4,5,6):
    N=primitive(k)
    print("decorated minimized",k,len(N[0]),flush=True)
    save('six_decor'+str(k),N)
    D=detector(k,N)
    save('six_degree'+str(k),D)
    print("degree minimized, output histogram, elapsed",k,len(D[0]),
          sorted(Counter(map(int,D[1])).items()),round(time.monotonic()-start,2),flush=True)
```
