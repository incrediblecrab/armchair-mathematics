```python
from pathlib import Path
src = r'''
import itertools as it
import numpy as np
from functools import lru_cache

pairs = tuple(it.combinations(range(6), 2))
perms = tuple(it.permutations(range(6)))
I = tuple(range(6))
valid = np.array([4*a+b for a in range(4) for b in range(4) if a != b], np.uint32)

@lru_cache(None)
def universe():
    k = np.arange(12**5, dtype=np.uint32)
    raw = np.ones(k.size, np.uint32)
    swapped = raw.copy()
    sw = [0,1,3,2]
    sd = np.array([4*sw[v//4]+sw[v%4] for v in valid], np.uint32)
    for i in range(1,6):
        d = k%12
        raw |= valid[d] << (4*i)
        swapped |= sd[d] << (4*i)
        k //= 12
    raw = np.sort(raw[raw <= swapped])
    lut = np.full(1<<24, -1, np.int32)
    idx = np.arange(len(raw), dtype=np.int32)
    for p in it.permutations(range(4)):
        m = np.array([4*p[d//4]+p[d%4] for d in range(16)], np.uint32)
        r = np.zeros_like(raw)
        for i in range(6):
            r |= m[(raw>>(4*i))&15] << (4*i)
        lut[r] = idx
    assert len(raw) == (12**6+6*2**6)//24
    return raw,lut

def action(idx, p=I, reverse=False):
    raw,lut = universe()
    r = raw[idx]
    t = np.zeros_like(r)
    for i,j in enumerate(p):
        d = (r>>(4*j))&15
        if reverse:
            d = ((d&3)<<2)|(d>>2)
        t |= d << (4*i)
    return lut[t]

def shore(kind):
    if kind == 'P':
        e = [(i,(i+1)%5) for i in range(5)]
        ports = list(range(5))
        n,h = 5,0
    else:
        e = [(0,1)]
        for x,(a,b) in enumerate([(0,2),(0,3),(1,2),(1,3),(2,3)],4):
            e += [(a,x),(x,b)]
        ports = list(range(4,9))
        n,h = 9, (8 if kind=='K23' else 4)
    e += [(h,n),(n,n+1),(n+1,n+2),(n+2,n)]
    return n+3,e,tuple([v for v in ports if v!=h]+[n+1,n+2]),(n,n+1,n+2)

def open_table(n,e,ports,tri):
    raw,lut = universe()
    a = [[] for _ in range(n)]
    for x,y in e:
        a[x].append(y)
        a[y].append(x)
    assert len(set(ports))==6 and all(len(a[i])==(2 if i in ports else 3) for i in range(n))
    c = [-1]*n
    for v,z in zip(tri, range(3)):
        c[v] = z
    out = np.zeros(len(raw), bool)
    full = 0
    def dfs():
        nonlocal full
        if -1 not in c:
            full += 1
            r = np.zeros(1, np.uint32)
            for i,v in enumerate(ports):
                b,d = (c[w] for w in a[v])
                ext = [z for z in range(4) if z!=c[v] and len({b,d,z})==2]
                assert len(ext)==2
                r = np.concatenate([r | np.uint32((4*c[v]+z)<<(4*i)) for z in ext])
            ids = lut[r]
            assert min(ids)>=0
            out[ids]=True
            return
        v = max((i for i in range(n) if c[i]<0),
                key=lambda u:(sum(c[w]>=0 for w in a[u]),len(a[u]),-u))
        for z in range(4):
            if any(c[w]==z for w in a[v]):
                continue
            c[v]=z
            if all(len(a[w])<3 or any(c[t]<0 for t in a[w]) or
                   len({c[t] for t in a[w]})==2 for w in a[v]):
                dfs()
            c[v]=-1
    dfs()
    return out,full

@lru_cache(None)
def transitions(pair):
    raw,lut = universe()
    i,j = pair
    di,dj = (raw>>(4*i))&15,(raw>>(4*j))&15
    a,b,c,d = di>>2,di&3,dj>>2,dj&3
    clear = np.uint32(0xffffff ^ ((15<<(4*i))|(15<<(4*j))))
    src,dst = [],[]
    def two(x,y,z):
        return ((x==y).astype(np.int8)+(x==z)+(y==z))==1
    for x,y in it.product(range(4),repeat=2):
        ok = (b!=d)&(x!=b)&(y!=d)&two(a,d,x)&two(c,b,y)
        s = np.flatnonzero(ok).astype(np.int32)
        t = ((raw[s]&clear) | ((4*b[s]+x)<<(4*i)) | ((4*d[s]+y)<<(4*j)))
        src.append(s)
        dst.append(lut[t])
    return np.concatenate(src),np.concatenate(dst)

def rung(T,pair):
    s,d = transitions(pair)
    U = np.zeros_like(T)
    U[d[T[s]]] = True
    return U

def base(k):
    return open_table(*shore(k))[0]
'''
Path('rung6_exp.py').write_text(src)
import rung6_exp as m
import numpy as np
raw,lut=m.universe()
print("proper directed six-port colour orbits:",len(raw))
for kind in ['P','K02','K23']:
    t,n=m.open_table(*m.shore(kind))
    np.save('rung6_'+kind+'.npy',t)
    a=[int(m.rung(t,p).sum()) for p in m.pairs]
    print(kind,"internal assignments with triangle fixed:",n,"frontier size:",int(t.sum()),
          "one-rung sizes in lexicographic pair order:",a)
    # Independent check: expand the graph, then enumerate its open colourings.
    N,e,ports,tri=m.shore(kind)
    i,j=1,4
    q=list(ports)
    q[i],q[j]=N,N+1
    u,_=m.open_table(N+2,e+[(ports[i],N),(ports[j],N+1),(N,N+1)],q,tri)
    assert np.array_equal(u,m.rung(t,(i,j)))
print("expanded-shore checks passed")
```
