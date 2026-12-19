```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import time, zlib, base64
import numpy as np

start = time.monotonic()
def C(n,k): return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k): return sum(C(n,i) for i in range(k+1))
def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

layers=[(a,b) for a in range(6) for b in range(6-a)]
H=np.array([8192,3172,1588,598,158,26,3172,968,370,112,22,
            1588,370,98,18,598,112,18,158,22,26],dtype=np.int64)
def rankcap(a,b,k):
    t=max(2*a,2*k-13+2*b)
    if t>k: return 0
    if t<=max(0,2*k-13): return C(13,k)
    return max(sum(C(t+2*i,j)*C(13-t-2*i,k-j) for j in range(t+i,k+1))
               for i in range(min(k-t,(13-t)//2)+1))
G=np.array([[rankcap(a,b,k) for k in range(14)] for a,b in layers])
J=np.arange(14,dtype=np.int16)
pr=np.array([[(s&((1<<j)-1)).bit_count() for j in range(14)] for s in range(8192)],
            dtype=np.int16)
ss=[]; ids=[]
k=pr[:,-1]; peak=(2*pr-J).max(axis=1)
for t,(a,b) in enumerate(layers):
    ix=np.flatnonzero(peak>=np.maximum(2*a,2*k+2*b-13))
    ss.extend(ix); ids.extend([t]*len(ix))
S=np.array(ss); ids=np.array(ids)
A,D=np.array(layers,dtype=np.int16)[ids].T
P=pr[S].T.copy(); K=P[-1]; h=K+D-A
F=P-A; Z=13-J[:,None]-K+P
cell=ids*14+K
N=len(ids); full=(1<<N)-1
def profile(mask):
    sizes=np.bincount(cell[mask],minlength=294).reshape(-1,14)
    return np.minimum(H,np.minimum(G,sizes).sum(axis=1))

ab=np.array([(p,q) for p in range(2,487) for q in range(p,487)],dtype=np.int64)
ch=np.array([[C(n,i) for i in range(7)] for n in range(487)],dtype=np.int64)
ls=np.array([[L(n+2*i,i) for i in range(7)] for n in range(487)],dtype=np.int64)
p,q=ab.T
ww=np.stack([ch[p,a]*ch[q,b] for a,b in layers],axis=1)
prod=2*ls[p]*ls[q,::-1]
bb=prod.max(axis=1)
ix=np.flatnonzero(ww@H>bb)
ab,w,B,prod=ab[ix],ww[ix],bb[ix],prod[ix]; p,q=ab.T
del ww
nodes=[]
for U in range(6):
    for V in range(6):
        base=(A<=U)&(D<=V)&(K>=A+U)&(K<=13-D-V)
        for jj in np.unique(K[base&(A==U)]):
            j=int(jj)
            m=base&((A<U)|(K>=j))&(P[j]>=A+U)&(Z[j]>=D)
            for ll in np.unique(K[m&(D==V)]):
                ell=int(ll)
                v=m&((D<V)|(K<=ell))&(P[ell]>=A)&(Z[ell]>=D+V)
                if not ((v&(A==U)&(K==j)).any() and (v&(D==V)&(K==ell)).any()):
                    continue
                cap=profile(v)
                live=np.flatnonzero((p>=U)&(q>=V)&(w@cap>B))
                if len(live):
                    nodes.append(((U,V,j,ell),np.flatnonzero(v),cap,live))
assert len(nodes)==555 and sum(len(n[3]) for n in nodes)==9516
print("anchor sizes (min/median/max):",
      np.percentile([len(n[1]) for n in nodes],[0,50,100]),flush=True)

# For fixed x, calculate its exact CLOSED neighborhood. The two
# inequalities at a given prefix are intersected before taking the union.
# Split half of a 28k-bit row at a time only implicitly by Python integers.
def make_graph(order):
    X=F[:,order]; Y=X-h[order]
    xlists=X.T.tolist(); ylists=Y.T.tolist()
    hi=[{k:bits(row>=k) for k in range(-32,33)} for row in X]
    hj=[{k:bits(row>=k) for k in range(-32,33)} for row in Y]
    rows=[]
    for f,g in zip(xlists,ylists):
        m=0
        for j in range(14):
            m |= hi[j][j-f[j]] & hj[j][j-13-g[j]]
        rows.append(m)
    return rows

adj=make_graph(np.arange(N))
for x in range(0,N,193):
    direct=(F+F[:,x,None]-J[:,None]).max(axis=0)>=np.maximum(0,h+h[x]-13)
    assert adj[x]==bits(direct) and ((adj[x]>>x)&1)
deg=np.fromiter((m.bit_count() for m in adj),dtype=np.int32,count=N)
print("exact zero-sextic graph vertices, edges:",N,(int(deg.sum())-N)//2,flush=True)
del adj

# Each independent class in the compatibility graph consumes at most
# one vertex of a clique. Store the incidence of every layer as a bitset
# over the classes. Partitions are replayed from the anchor and order ID.
def partition(mask,conflict,lid):
    sets=[bytearray((mask.bit_count()+7)//8) for _ in layers]
    c=0
    while mask:
        left=mask
        while left:
            bit=left&-left
            v=bit.bit_length()-1
            sets[lid[v]][c>>3] |= 1<<(c&7)
            mask ^= bit
            left=(left^bit)&conflict[v]
        c+=1
    return tuple(int.from_bytes(s[:(c+7)//8],"little") for s in sets),c

# For S the first i layers in decreasing weight order, an exact upper
# on sum_{l in S} z_l is |union_{l in T} colors(l)| + sum_{S\T} cap_l
# for ANY T subset S. Find a useful T by monotone deletion and take
# the minimum with the preceding prefix cap plus the new layer cap.
# Discrete summation by parts gives an integer upper on the objective.
def coloring_upper(W,cap,colors):
    order=sorted((i for i in range(21) if W[i] and cap[i]),
                 key=lambda i:(-W[i],i))
    if not order: return 0
    val=prev=0; T=[]; union=0; dropped=0
    for pos,i in enumerate(order):
        T.append(i); union |= colors[i]
        # Removing a layer is useful iff it releases >cap[i] colors.
        while len(T)>0:
            pre=[0]
            for z in T: pre.append(pre[-1]|colors[z])
            suff=0; win=0; chosen=None
            for z in range(len(T)-1,-1,-1):
                j=T[z]; u=pre[z]|suff
                gain=union.bit_count()-u.bit_count()-cap[j]
                if gain>win: win,chosen,newu=gain,z,u
                suff |= colors[j]
            if chosen is None: break
            dropped+=cap[T.pop(chosen)]
            union=newu
        cur=min(prev+cap[i],dropped+union.bit_count())
        val+=(W[i]-(W[order[pos+1]] if pos+1<len(order) else 0))*cur
        prev=cur
    return val

# Prioritize nodes containing near-tie parameter pairs. Every successful
# leaf certificate needs only (node, parameter pair, ordering ID).
def proximity(i):
    vals=sorted(map(int,prod[i]),reverse=True)
    return Fraction(vals[0]-vals[1],vals[0])
nodes.sort(key=lambda n:(min(map(proximity,n[3])),n[0]))
left=[set(map(int,n[3])) for n in nodes]
best_seen=[{i:int(w[i]@n[2]) for i in z} for n,z in zip(nodes,left)]
ints=[tuple(map(int,row)) for row in w]
proof=bytearray(); hist=Counter()
def vint(x):
    x=int(x)
    while x>=128: proof.append((x&127)|128); x>>=7
    proof.append(x)
for mode in range(5):
    if mode and (time.monotonic()-start>235 or not any(left)): break
    # Reordering vertices changes only the greedy partition, not the graph.
    if mode==0: priority=-(A+D).astype(int)*128-D
    elif mode==1: priority=-np.array([C(4,int(a))*C(7,int(b)) for a,b in zip(A,D)])
    elif mode==2: priority=-np.array([C(9,int(a))*C(20,int(b)) for a,b in zip(A,D)])
    elif mode==3: priority=-(A+D).astype(int)*128-A
    else: priority=-np.array([C(2,int(a))*C(3,int(b)) for a,b in zip(A,D)])
    order=np.lexsort((S,ids,deg if mode==3 else -deg,priority))
    inverse=np.empty(N,dtype=np.int32); inverse[order]=np.arange(N)
    rows=make_graph(order)
    # Conflict rows have no diagonal. Intersection with every previous
    # row in a class certifies pairwise incompatibility, not just a path.
    conflict=[full^r for r in rows]; del rows
    lid=ids[order].tolist()
    num=cnt=0
    for t,(key,vs,cp,original) in enumerate(nodes):
        if not left[t]: continue
        if time.monotonic()-start>267: break
        m=np.zeros(N,dtype=bool); m[inverse[vs]]=True
        colors,nclass=partition(bits(m),conflict,lid)
        cap=tuple(map(int,cp)); done=[]
        for i in sorted(left[t]):
            up=coloring_upper(ints[i],cap,colors)
            best_seen[t][i]=min(best_seen[t][i],up)
            if up<=B[i]: done.append(i)
        if done:
            for z in (*key,mode,len(done)): vint(z)
            for i in done:
                for z in ab[i]: vint(z)
            left[t].difference_update(done)
            hist[mode]+=len(done)
        num+=1; cnt+=nclass
    print("order,nodes,classes,total closed,remaining leaves:",
          mode,num,cnt,sum(hist.values()),sum(map(len,left)),flush=True)
    del conflict
    if time.monotonic()-start>252: break
todo=set().union(*left)
print("remaining nodes/pairs/leaves:",sum(bool(x) for x in left),len(todo),sum(map(len,left)))
for i in sorted(todo,key=lambda i:(proximity(i),i))[:18]:
    zz=[(best_seen[t][i],nodes[t][0]) for t in range(len(nodes)) if i in left[t]]
    print("open p,q,B,count,worst upper and key:",*map(int,ab[i]),int(B[i]),len(zz),max(zz))
enc=base64.b85encode(zlib.compress(proof,9)).decode()
print("certificate encoding: concatenated unsigned LEB128 (U,V,j,l,order,#pairs,(p,q)*);",
      "zlib/base85 length",len(enc))
if len(enc)<=14000:
    print(enc)
else:
    # Equivalent smaller certificate: for every (quad,p,q), use the first
    # successful one of the recorded order IDs and regenerate its partition.
    print("implicit replay: regenerate partitions and apply coloring_upper in order",sorted(hist),
          "; successful leaves per order:",sorted(hist.items()))
```
