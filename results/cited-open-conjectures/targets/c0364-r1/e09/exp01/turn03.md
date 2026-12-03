```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import ctypes.util, hashlib, shutil, time
import numpy as np

# Self-contained: no files from earlier runs are required.
# Tied family: delta_1=delta_7=1, delta_3=delta_5=2.
# All three other deficits range independently from 2 to infinity.
n = 8
print("polyhedral tools", [(s, shutil.which(s)) for s in ("Normaliz", "normaliz", "z3")],
      [(s, ctypes.util.find_library(s)) for s in ("isl", "z3")], flush=True)

@lru_cache(None)
def lr2(l, m, v):
    if sum(l)+sum(m)!=sum(v) or any(x>y for x,y in zip(l,v)):
        return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,l[i]-1,-1)]
    tab={}; u=[0]*len(m)
    def visit(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for s in range(tab.get((i-1,j),-1)+1, min(i,tab.get((i,j+1),len(m)-1))+1):
            if u[s]==m[s] or (s and u[s]>=u[s-1]): continue
            tab[i,j]=s; u[s]+=1
            ans+=visit(k+1)
            u[s]-=1; del tab[i,j]
            if ans>=2: return 2
        return ans
    return visit(0)

def horns():
    D=[]; K=[]; R=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        P={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        pref={s:np.array([sum(v<=i for v in s) for i in range(7)]) for s in S}
        by={}
        for s in S: by.setdefault(sum(P[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(P[a])+sum(P[b]),()):
                if lr2(P[a],P[b],P[c])==1:
                    D.append(np.r_[pref[a]-pref[c],pref[b]-pref[c]])
                    K.append([int(i in c) for i in range(8)])
                    R.append(r)
    return np.array(D,dtype=np.int32),np.array(K,dtype=np.int32),np.array(R)
D,K,R=horns()
assert len(D)==8499 and D.min()==0
weyl=(R==1)|(R==7)
Dw,Kw=D[weyl],K[weyl]

def flows(d):
    x=np.zeros((8,8),np.int16)
    def visit(k,opened):
        if k==7:
            x[:k,k]=opened
            yield x.copy()
            return
        for kept in product(*(range(v+1) for v in opened)):
            born=d[k]-sum(kept)
            if born<0: continue
            x[:k,k]=[u-v for u,v in zip(opened,kept)]
            yield from visit(k+1,kept+(born,))
    yield from visit(0,())

def demands(x):
    row=x.cumsum(1,dtype=np.int16)
    tail=x[:,:,::-1].cumsum(2,dtype=np.int16)[:,:,::-1]
    a=np.zeros((len(x),7),np.int16); b=a.copy()
    for i in range(7):
        for k in range(i+1):
            a[:,i]=np.maximum(a[:,i],row[:,k,i+1]-(row[:,k-1,i] if k else 0))
        for j in range(i+1,8):
            b[:,i]=np.maximum(b[:,i],tail[:,i,j]-(tail[:,i+1,j+1] if j<7 else 0))
    return np.column_stack((a,b))

def parts(d,g):
    l=tuple(sum(g[i:7]) for i in range(8))
    m=tuple(sum(g[i+7:]) for i in range(8))
    q=(0,)+tuple(d)+(0,)
    v=tuple(l[i]+m[i]+q[i]-q[i+1] for i in range(8))
    return l,m,v

def rows(x,m):
    x=x.copy()
    for i in range(8): x[i,i]=m[i]-sum(map(int,x[i]))
    assert x.min()>=0
    return tuple("".join(str(i+1)*int(x[i,j]) for i in range(8)) for j in range(8))

def cost(g):
    run=ans=0
    for v in g:
        run=0 if v else run+1
        ans+=run
    return ans

def frontier(mask,up):
    z=mask.copy()
    for i in range(14):
        s=[slice(None)]*14; t=s.copy()
        s[i],t[i]=(slice(None,-1),slice(1,None)) if up else (slice(1,None),slice(None,-1))
        z[tuple(s)] &= ~mask[tuple(t)]
    return np.argwhere(z)

def bitpack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

def run(d):
    start=time.monotonic()
    x=np.stack(list(flows(d))); v=demands(x)
    lim=np.tile(d,2)
    assert np.all(v<=lim)
    # Once delta_i reaches delta_{i-1}+delta_{i+1}, every extra unit
    # forces one additional copy of x[i,i+1]. Conversely subtracting it
    # preserves cut totals and nonnegativity: all other intervals across
    # cut i also cross at least one of its neighboring cuts.
    spike=[i for i in (1,3,5) if d[i]==d[i-1]+d[i+1]]
    for i in spike:
        x[:,i,i+1]+=1
        expect=v.copy(); expect[:,[i,i+7]]+=1
        assert np.array_equal(demands(x),expect)
        x[:,i,i+1]-=1
    # The check at +1 proves stabilization for every h>=0: each demand
    # is a maximum of affine functions with slopes {0,1} at the growing
    # gap, or {-1,0} at its affected neighbor. No single demand sees
    # two spikes (the selected cuts are nonadjacent).
    shape=tuple(map(int,lim+1))
    cnt=np.zeros(shape,dtype=np.uint16)
    assert len(x)<65535
    np.add.at(cnt,tuple(v.T),1)
    for i in range(14): np.cumsum(cnt,axis=i,dtype=np.uint16,out=cnt)
    assert int(cnt.flat[-1])==len(x)
    bad=frontier(cnt<4,True)
    good=frontier(cnt>=4,False)
    bits=[[bitpack(v[:,i]<=k) for k in range(t+1)] for i,t in enumerate(lim)]
    cert=hashlib.sha256()
    for z in good:
        s=(1<<len(x))-1
        for i,k in enumerate(z): s &= bits[i][k]
        ids=[]
        for _ in range(4):
            q=s&-s; assert q
            ids.append(q.bit_length()-1); s-=q
        cert.update(bytes(z.tolist())+np.array(ids,dtype="<u2").tobytes())
    failures=Counter(); survivors=[]; log=hashlib.sha256()
    # A bad box means g'_i<=z_i whenever z_i<lim_i; all other g'_i
    # are unbounded paired-column rays. Actual gaps are g'_i+h_i on
    # both inputs at each free spike, with actual deficit d_i+h_i.
    # Horn slacks, partition gaps and widths are nondecreasing on all
    # these rays; put every free parameter at T to test the whole box.
    # At zero the Horn offset is >=-sum(d); a positive slope is >=1.
    T=6+2*sum(d)
    dl=list(d)
    for i in spike: dl[i]+=T
    off=K@np.diff([0]+dl+[0]).astype(np.int32)
    offw=off[weyl]
    for z in bad:
        g=np.where(z==lim,z+T,z).astype(np.int32)
        for i in spike: g[[i,i+7]]+=T
        g=tuple(map(int,g))
        l,m,w=parts(dl,g); gaps=tuple(y-y1 for y,y1 in zip(w,w[1:]))
        if min(gaps)<0: reason="partition"
        elif min(l[0],m[0])<5: reason="width"
        else:
            cst=cost(g[:7]),cost(g[7:]),cost(gaps)
            if max(cst)>9 or sum(cst)>13: reason="cost"
            elif np.min(Dw@g+offw)<1: reason="Weyl equality/infeasible"
            else:
                sl=D@g+off
                if sl.min()<1: reason="other Horn equality/infeasible"
                else:
                    reason="survives"
                    ids=np.flatnonzero(np.all(v<=z,axis=1))
                    xx=x[ids].copy()
                    for i in spike: xx[:,i,i+1]+=T
                    survivors.append((l,m,w,len(ids),tuple(rows(y,m) for y in xx),
                                      int(sl[~weyl].min())))
        failures[reason]+=1
        log.update(bytes(z.tolist())+reason.encode()+b"\0")
    print("base",d,"spikes(1-based)",[i+1 for i in spike],"flows",len(x),
          "maximal <4 boxes",len(bad),"minimal >=4 boxes",len(good),
          "exclusions",dict(failures),"certificate hashes",log.hexdigest()[:20],
          cert.hexdigest()[:20],"seconds",round(time.monotonic()-start,2),flush=True)
    if survivors: print("SURVIVOR",survivors[0],flush=True)
    return len(good),len(bad),len(survivors)

tot=[0,0,0]
for p,q,r in product(range(2,4),range(2,5),range(2,4)):
    ans=run((1,p,2,q,2,r,1))
    tot=[a+b for a,b in zip(tot,ans)]
print("TOTAL minimal good, maximal bad, surviving bad",tot,flush=True)
```
