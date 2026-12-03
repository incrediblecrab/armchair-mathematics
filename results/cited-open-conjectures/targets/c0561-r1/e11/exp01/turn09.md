```python
import numpy as np
from collections import Counter
from functools import lru_cache
from time import monotonic
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

# For maximum rank 7, a shattered seven-set must itself be a member.
# Charge a selected seven-orbit 7 rather than 10 unless some non-full
# trace is missing. In the bad branch pin the orbit and forbid every
# provider of one such trace. In the good branch the charge is linear,
# so a single weighted antichain width bounds all remaining selections.
def solve(m, budget):
    start=monotonic()
    pw=[1]
    for _ in range(15):
        u=2*pw[-1]; pw.append(u^(19 if u&16 else 0))
    assert len(set(pw[:-1]))==15 and pw[-1]==1
    lg={a:i for i,a in enumerate(pw[:-1])}
    pm=np.array([[b if x==0 else b^pw[(e+(1<<f)*lg[x])%15]
                  for x in range(16)] for f in range(4)
                 for e in range(15) for b in range(16)],dtype=np.int32)
    group=np.array([16*e+b for e in range(0,15,15//m) for b in range(16)])
    tab=[]
    for off in (0,8):
        v=np.zeros((256,960),dtype=np.uint16)
        for t in range(1,256):
            v[t]=v[t&(t-1)]|(1<<pm[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def img(s):return tab[0][s&255]|tab[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32); reps=[]; w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s)[group])
            oid[o]=len(w);reps.append(s);w.append(len(o))
    inds=[i for i,s in enumerate(reps) if s.bit_count()<=7]
    n=len(inds); ren=np.full(len(w),n,dtype=np.int32);ren[inds]=np.arange(n)
    oid=ren[oid]; w=np.array([w[i] for i in inds],dtype=np.int32)
    reps=[reps[i] for i in inds];rk=[s.bit_count() for s in reps]
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    bb=[1<<i for i in range(n)]
    def bits(a):
        while a:
            b=a&-a;yield b.bit_length()-1;a-=b
    def mask(it):return sum(bb[int(i)] for i in it if i<n)
    ALL=(1<<n)-1; rank=[mask(i for i in range(n) if rk[i]==k) for k in range(8)]
    S7=rank[7]
    comp=[];rr=[];cc=[];dd=[]
    def edge(i,j,v):
        rr.append(i);cc.append(j);dd.append(v)
    for i,s in enumerate(reps):
        comp.append(mask(set(oid[sub(s)])|set(oid[s|sub(65535^s)])))
        edge(2*n,i,0); edge(n+i,2*n+1,0);edge(n+i,i,1000000)
        if rk[i]<7:
            for j in set(oid[[s|(1<<k) for k in range(16) if not s>>k&1]]):
                edge(i,n+int(j),1000000)
    graph=csr_matrix((np.array(dd,dtype=np.int32),(rr,cc)),shape=(2*n+2,2*n+2))
    def loc(i,j):
        a=graph.indptr[i]
        return a+np.searchsorted(graph.indices[a:graph.indptr[i+1]],j)
    src=np.array([loc(2*n,i) for i in range(n)])
    dst=np.array([loc(n+i,2*n+1) for i in range(n)])
    def vec(M):
        return np.unpackbits(np.frombuffer(M.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n]
    @lru_cache(maxsize=130000)
    def width(V,good):
        a=w*(10*vec(V)-3*vec(good))
        graph.data[src]=a;graph.data[dst]=a
        return int(a.sum()-maximum_flow(graph,2*n,2*n+1).flow_value)
    def W(V,good):return width(V,V&good)
    assert W(ALL,S7)==80080 and W(ALL,0)==114400
    target=80080
    # Child universe includes its newly pinned i but removes every
    # other orbit comparable to i. Dominated child universes can be
    # discarded for the existence test with this same pin.
    us={}
    for i in bits(S7):
        a=sub(reps[i]); b=sub(65535^reps[i])
        hits=np.zeros((128,n+1),dtype=np.uint8)
        hits[np.arange(128)[:,None],oid[a[:,None]|b]]=1
        cut=[int.from_bytes(r.tobytes(),'little') for r in
             np.packbits(hits[:,:n],axis=1,bitorder='little')]
        Z=(ALL&~comp[i])|bb[i]
        vals=sorted({Z&~t for t in cut[:-1] if not t&bb[i]},
                    key=int.bit_count,reverse=True)
        us[i]=[]
        for z in vals:
            if not any(z&~u==0 for u in us[i]) and W(z,0)>target:
                us[i].append(z)
    print('order',m,'root viable nonfull-trace cuts per selected 7-orbit',
          dict(Counter(map(len,us.values()))),'setup seconds',
          round(monotonic()-start,2),flush=True)
    stats=Counter()
    def recurse(V,pins,good,bad):
        stats['nodes']+=1
        if monotonic()-start>budget: raise TimeoutError
        if W(V,good)<=target:
            stats['width prune']+=1;return
        if W(V,S7&~bad)>target:
            # Even charging ALL undecided selected 7-orbits as shattered
            # leaves positive Delta. Recover a maximizing antichain.
            z=V; score=W(z,S7&~bad)
            for i in bits(V&~pins):
                if W(z&~bb[i],S7&~bad)==score:z&=~bb[i]
            F=np.flatnonzero(np.isin(oid,list(bits(z))))
            assert all(not(comp[i]&z&~bb[i]) for i in bits(z))
            h=sum(int(w[i]) for i in bits(S7) if len(np.unique(F&reps[i]))==128)
            assert 10*(len(F)-8008)-3*h>0
            print('POSITIVE SECTION',m,'size,h7,h8,delta',len(F),h,0,
                  10*(len(F)-8008)-3*h,'representatives',
                  [hex(reps[i]) for i in bits(z)],flush=True)
            raise ArithmeticError
        # Any bad branch with optimistic weighted width <= target is
        # impossible. Repricing its parent orbit may kill more branches.
        cur=[(i,[V&u for u in us[i] if not pins&~u])
             for i in bits(V&S7&~(good|bad))]
        while True:
            todo=[]; add=0
            for i,opts in cur:
                children=[]
                for z in sorted(set(opts),key=int.bit_count,reverse=True):
                    if any(z&~q==0 for q in children):continue
                    if W(z,good)>target:children.append(z)
                if children:todo.append((i,children))
                else:add|=bb[i]
            good|=add
            if W(V,good)<=target:
                stats['propagation prune']+=1;return
            cur=todo
            if not add:break
        assert cur
        # First bad orbit in this order; all earlier ones get repriced.
        cur.sort(key=lambda t:(len(t[1]),-int(w[t[0]]),t[0]))
        for i,children in cur:
            for z in children:
                recurse(z,pins|bb[i],good,bad|bb[i])
            good|=bb[i]
            if W(V,good)<=target:break
    try:
        # Split by a minimum-rank pin, quotienting by the semilinear
        # normalizer. Pure rank 7 is already covered by downshifts.
        for r in (0,1,2,3,4,5,6):
            R=sum(rank[r:]); cases=[]
            for i in bits(rank[r]):
                if int(img(reps[i]).min())!=reps[i]:continue
                V=(R&~comp[i])|bb[i]
                if W(V,0)>target:cases.append((i,V))
            done=0
            for i,V in cases:
                recurse(V,bb[i],0,0);done+=1
            print('order',m,'minimum rank',r,'all viable pins certified',
                  done,'cumulative',dict(stats),'seconds',
                  round(monotonic()-start,2),flush=True)
        print('EXACT maximum for all rank<=7 (and all rank>=9)',m,0,flush=True)
    except TimeoutError:
        print('timeout order',m,'minimum rank',r,'completed viable pins',
              done,'of',len(cases),'current',hex(reps[i]),dict(stats),flush=True)
    except ArithmeticError:pass

solve(15,155)
solve(5,90)
```
