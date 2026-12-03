```python
from time import monotonic
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

# Every positive section has size >=8009. Classify which pairs of
# occupied endpoint ranks can even pass this test, first allowing
# intervening ranks, then with only the endpoints permitted. Force BOTH
# endpoint orbits; the weighted width is attained since the forced
# orbits are isolated in the permitted poset. A surviving width is
# not a VC or Delta certificate.
def experiment(m, GL, powers, lg, deadline):
    start=monotonic()
    def tables(perms):
        tabs=[]
        for off in (0,8):
            z=np.zeros((256,len(perms)),dtype=np.uint16)
            for x in range(1,256):
                j=(x&-x).bit_length()-1
                z[x]=z[x&(x-1)]|(1<<perms[:,off+j])
            tabs.append(z)
        return tabs
    mult=np.array([[0 if not x else powers[(lg[x]+e)%15] for x in range(16)]
                   for e in range(15)],dtype=np.int32)
    perms=np.array([mult[e]^b for e in range(0,15,15//m) for b in range(16)])
    tab=tables(perms)
    def img(s,t):
        return t[0][s&255]|t[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
    for s in range(65536):
        if oid[s]<0:
            orb=np.unique(img(s,tab))
            oid[orb]=len(w);reps.append(s);w.append(len(orb))
    n=len(w);rk=np.array([s.bit_count() for s in reps])
    w=np.array(w,dtype=np.int32)
    if m==1:
        norm=GL
    else:
        ok=np.zeros(len(GL),dtype=bool)
        for t in range(1,m):
            if np.gcd(t,m)==1:
                ok|=np.all(GL[:,mult[15//m]]==mult[(t*(15//m))%15][GL],axis=1)
        norm=GL[ok]
    tabN=tables(norm)
    canon=np.array([oid[img(s,tabN)].min() for s in reps])
    fixed=np.flatnonzero(canon==np.arange(n))
    bb=[1<<i for i in range(n)]
    def mask(it):return sum(bb[int(i)] for i in it)
    def bits(a):
        while a:
            b=a&-a;yield b.bit_length()-1;a^=b
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    R=[mask(np.flatnonzero(rk==k)) for k in range(17)]
    comp=[];rr=[];cc=[];dd=[]
    def edge(i,j,v):
        rr.append(i);cc.append(j);dd.append(v)
    for i,s in enumerate(reps):
        comp.append(mask(np.unique(np.r_[oid[sub(s)],oid[s|sub(65535^s)]])))
        edge(2*n,i,w[i]);edge(n+i,2*n+1,w[i]);edge(n+i,i,65537)
        for j in np.unique(oid[[s|(1<<d) for d in range(16) if not s>>d&1]]):
            edge(i,n+int(j),65537)
    g=csr_matrix((np.array(dd,dtype=np.int32),(rr,cc)),shape=(2*n+2,2*n+2))
    def loc(i,j):
        a=g.indptr[i];return a+np.searchsorted(g.indices[a:g.indptr[i+1]],j)
    src=np.array([loc(2*n,i) for i in range(n)])
    dst=np.array([loc(n+i,2*n+1) for i in range(n)])
    def vec(x):
        return np.unpackbits(np.frombuffer(x.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n]
    @lru_cache(maxsize=24000)
    def width(V):
        a=w*vec(V);g.data[src]=a;g.data[dst]=a
        return int(a.sum()-maximum_flow(g,2*n,2*n+1).flow_value)
    assert width((1<<n)-1)==12870
    # Orbit representatives for the second pin under the stabilizer
    # of the FIRST ORBIT, not just of one labeled representative.
    @lru_cache(None)
    def second(i,b):
        fix=np.flatnonzero(oid[img(reps[i],tabN)]==i)
        ans=[]
        for j in bits(R[b]&~comp[i]):
            s=reps[j]
            if j==int(oid[tabN[0][s&255,fix]|tabN[1][s>>8,fix]].min()):
                ans.append(j)
        return tuple(sorted(ans,key=lambda j:(int(w[j]),j)))
    def search(a,b,U):
        # If either endpoint alone makes the width too small, every
        # pair involving that normalizer class is excluded.
        l=[(int(i),width((U&~comp[i])|bb[i])) for i in fixed if rk[i]==a]
        r={int(i):width((U&~comp[i])|bb[i]) for i in fixed if rk[i]==b}
        tested=0;best=0
        for i,wi in sorted(l,key=lambda z:-z[1]):
            if wi<=8008 or max(r.values())<=8008:break
            V=(U&~comp[i])|bb[i]
            for j in sorted(second(i,b),key=lambda j:-r[int(canon[j])]):
                if r[int(canon[j])]<=8008:break
                if monotonic()>deadline:raise TimeoutError
                Z=(V&~comp[j])|bb[j]
                u=width(Z);tested+=1;best=max(best,u)
                if u>8008:return (i,j,u),tested
        return None,tested
    print('order',m,'subset orbits',n,'normalizer orbit classes',len(fixed),flush=True)
    # By complement choose a+b<=16; by LYM an interval must meet 7,8,9.
    ranges=[(a,b) for a in range(8) for b in range(max(a+1,7),17-a)]
    results={};total=0
    for mode in ('interval','two ranks'):
        survive=[];done=0;cases=0
        try:
            for a,b in ranges:
                if mode=='two ranks' and not results.get((a,b)):
                    done+=1;continue
                if mode=='two ranks' and b==a+1:
                    res=results[a,b]
                else:
                    U=sum(R[a:b+1]) if mode=='interval' else R[a]|R[b]
                    res,t=search(a,b,U);cases+=t
                if mode=='interval':results[a,b]=res
                done+=1
                if res:
                    i,j,z=res
                    survive.append((a,b,z,hex(reps[i]),hex(reps[j])))
        except TimeoutError:
            print('time limit in range',a,b,flush=True)
        total+=cases
        print('order',m,mode,'tested ranges',done,'of',len(ranges),
              'exact two-pin flow calls',cases,'surviving (min,max,attained width,one pin each)',
              survive,'seconds',round(monotonic()-start,2),flush=True)
        if done!=len(ranges):break
    print('distinct width evaluations',width.cache_info().misses,flush=True)

pw=[1]
for _ in range(15):
    u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
assert pw[-1]==1 and len(set(pw[:-1]))==15
lg={a:i for i,a in enumerate(pw[:-1])}
def extend(v):
    if len(v)==16:yield v;return
    for b in range(1,16):
        if b not in v:yield from extend(v+[b^x for x in v])
GL=np.array(list(extend([0])),dtype=np.int32)
assert GL.shape==(20160,16)
for m,t in [(15,10),(5,60),(3,72),(1,115)]:
    experiment(m,GL,pw,lg,monotonic()+t)
```
