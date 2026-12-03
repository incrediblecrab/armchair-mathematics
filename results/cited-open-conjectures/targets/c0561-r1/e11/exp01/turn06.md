```python
import numpy as np
from math import comb
from collections import Counter
from functools import lru_cache
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from time import monotonic

# Pair a uniformly random prefix chain with its reverse (suffix) chain.
# Each chain scores C(16,k) if it meets G at rank k, else zero.
# Subtract 34320 for each shattered end seven-face, in units of 10.
# The expected total score minus 160160 is exactly 2*Delta.
W=[comb(16,k) for k in range(17)]
ordinary=[]
for a in range(17):
    for b in range(17):
        if min(a,b)<=8<=max(a,b):
            continue  # the middle eight-face on the larger side has both extremes
        forced=int(a>=7 and b<=9)+int(b>=7 and a<=9)
        D=10*(W[a]+W[b]-16016)-34320*forced
        if W[a]+W[b]>16016:
            ordinary.append((a,b,forced,D))
assert max(t[-1] for t in ordinary)==0 and max(W)<16016
print('noncrossing rank pairs with positive gross score',ordinary,flush=True)
# Consequently there must be a positive local configuration of one of
# two kinds: a crossing rank pair with a missing non-extreme eight-trace,
# or one of the ordinary rank pairs with a missing forced seven-trace.
# Enumerate labeled witnesses before taking their orbit IDs, so the two
# members really can occur on opposite chains.

start=monotonic()
pw=[1]
for _ in range(15):
    u=2*pw[-1]; pw.append(u^(19 if u&16 else 0))
assert pw[-1]==1 and len(set(pw[:-1]))==15
lg={a:i for i,a in enumerate(pw[:-1])}
p=np.array([[b if x==0 else b^pw[(e+(1<<f)*lg[x])%15] for x in range(16)]
            for f in range(4) for e in range(15) for b in range(16)],dtype=np.int32)
tab=[]
for off in (0,8):
    z=np.zeros((256,len(p)),dtype=np.uint16)
    for t in range(1,256):
        z[t]=z[t&(t-1)]|(1<<p[:,off+(t&-t).bit_length()-1])
    tab.append(z)
def img(t,I):
    return tab[0][t&255,I]|tab[1][t>>8,I]
oid=np.full(65536,-1,dtype=np.int32); reps=[]; w=[]
for t in range(65536):
    if oid[t]<0:
        q=np.unique(img(t,slice(240)))
        oid[q]=len(w); reps.append(t); w.append(len(q))
n=len(w)
def sub(s):
    v=[0]
    while s:
        b=s&-s; s-=b; v += [t|b for t in v]
    return v
def mask(it): return sum(1<<int(i) for i in it)
ranks=[s.bit_count() for s in reps]
def rankrange(a,b): return mask(i for i,k in enumerate(ranks) if a<=k<=b)
comp=[]
ri=[];ci=[];va=[]
def edge(i,j,v):
    ri.append(i);ci.append(j);va.append(v)
for i,s in enumerate(reps):
    comp.append(mask(set(oid[sub(s)])|set(oid[[s|t for t in sub(65535^s)]])))
    edge(2*n,i,w[i]);edge(n+i,2*n+1,w[i]);edge(n+i,i,65537)
    for j in set(oid[[s|1<<k for k in range(16) if not s>>k&1]]):
        edge(i,n+int(j),65537)
graph=csr_matrix((np.array(va,dtype=np.int32),(ri,ci)),shape=(2*n+2,2*n+2))
def loc(r,c):
    lo=graph.indptr[r]
    return lo+np.searchsorted(graph.indices[lo:graph.indptr[r+1]],c)
src=[loc(2*n,i) for i in range(n)]
snk=[loc(n+i,2*n+1) for i in range(n)]
warr=np.array(w,dtype=np.int32)
@lru_cache(maxsize=131072)
def width(V):
    caps=warr*np.unpackbits(np.frombuffer(V.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n]
    graph.data[src]=caps; graph.data[snk]=caps
    return int(caps.sum())-int(maximum_flow(graph,2*n,2*n+1).flow_value)
assert width((1<<n)-1)==12870
faces=[]
for s in reps:
    if s.bit_count() not in (7,8) or np.min(img(s,slice(None)))!=s: continue
    stab=np.flatnonzero(img(s,slice(None))==s)
    ext=sub(65535^s)
    cuts=[]
    for t in sub(s)[1:-1]:
        if np.min(img(t,stab))!=t: continue
        cuts.append((t,mask(set(oid[[t|q for q in ext]]))))
    faces.append((s,cuts,ext))
print('normalizer representatives',Counter(s.bit_count() for s,_,_ in faces),flush=True)

def seeds(lo,hi):
    R=rankrange(lo,hi); out={}; stat=Counter(); gross=Counter()
    for s,cuts,ext in faces:
        k=s.bit_count()
        P=set()
        # A is the full-trace witness, B the empty-trace witness.
        # At a seven-face the noncrossing bad rank pairs force this
        # face to equal either A (rank 7) or the complement of B (rank 9).
        for u in ext:
            A=s|u; a=A.bit_count()
            if not lo<=a<=hi: continue
            for B in ext:
                b=B.bit_count()
                if not lo<=b<=hi or W[a]+W[b]<=16016: continue
                if k==7:
                    if not ((a==7 and b in (6,7)) or (b==9 and a in (9,10))):
                        continue
                elif not b<=8<=a: continue
                if (A&B).bit_count()!=max(0,a+b-16): continue
                i,j=int(oid[A]),int(oid[B])
                if i!=j and comp[i]>>j&1: continue
                P.add((i,j))
        for t,cut in cuts:
            U=R&~cut
            if width(U)<=8008: continue
            for i,j in P:
                pins=(1<<i)|(1<<j)
                if pins&cut: continue
                stat['compatible']+=1
                V=(U&~(comp[i]|comp[j]))|pins
                size=width(V)
                if size<=8008: continue
                key=(V,pins)
                if key not in out:
                    out[key]=(s,t,i,j,size)
                    gross[k,min(t.bit_count(),k-t.bit_count())]+=1
    print('range',lo,hi,'compatible',stat['compatible'],'distinct surviving seeds',
          len(out),'by (face,trace weight)',dict(sorted(gross.items())),flush=True)
    return out

# Earlier endpoint-width results reduce order 15, up to complement, to
# these two intervals (the separate [6,9] and [6,10] exact-endpoint
# cases were excluded). The census below is independent on each interval.
allseeds=[]
for lo,hi in [(5,8),(7,9)]:
    O=seeds(lo,hi); allseeds.append(O)
    if O:
        vals=[q[-1] for q in O.values()]
        print('width min,max',min(vals),max(vals),'largest seed (s,t,A_rep,B_rep,width)',
              [(hex(s),hex(t),hex(reps[i]),hex(reps[j]),v)
               for s,t,i,j,v in [max(O.values(),key=lambda z:z[-1])]],flush=True)

# For selected families restricted to a seed, if size exceeds the
# maximum width after cutting any one trace at S, S must be shattered.
# Refine all 7-face thresholds; all 8-face thresholds cap the size.
F=[]
for i,s in enumerate(reps):
    k=ranks[i]
    if k not in (7,8): continue
    a=np.array(sub(s),dtype=np.int32); b=np.array(sub(65535^s),dtype=np.int32)
    hits=np.zeros((len(a),n),dtype=np.bool_)
    hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=True
    ps=sorted(set(int.from_bytes(x.tobytes(),'little') for x in
                  np.packbits(hits,axis=1,bitorder='little')),key=int.bit_count)
    F.append((k,w[i],ps))
def threshold(V,pins,size):
    hi=min(11440,size); seven=[]
    for k,wf,ps in F:
        if k!=7: continue
        M=0
        for t in ps:
            if not t&pins:
                M=max(M,width(V&~t))
                if M>=hi: break
        seven.append((M,wf))
    def upper():
        return max([0]+[10*(x-8008)-3*sum(v for M,v in seven if M<x)
                        for x in {hi,*[M for M,v in seven]} if 8008<x<=hi])
    if upper()==0: return 0
    for k,wf,ps in F:
        if k!=8:continue
        M=0
        for t in ps:
            if not t&pins:
                M=max(M,width(V&~t))
                if M>=hi: break
        hi=min(hi,M)
        if upper()==0:return 0
    return upper()
# When scanning trace options stop as soon as the current cap is reached.
# Partial thresholds in that case are lower than the real maximum but
# only for M>=hi; they never mark a feasible size <=hi as shattered.
rng=np.random.default_rng(16)
for O in allseeds:
    keys=list(O);rng.shuffle(keys)
    cleared=done=0;worst=0
    for V,pins in keys:
        if monotonic()-start>240:break
        u=threshold(V,pins,O[V,pins][-1])
        done+=1; cleared+=int(u==0);worst=max(worst,u)
    print('refined',done,'of',len(keys),'excluded',cleared,'largest remaining upper',worst,flush=True)
print('integer width cache',width.cache_info(),'seconds',round(monotonic()-start,2))
```
