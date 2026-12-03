```python
from math import comb
from functools import cache
from fractions import Fraction
from collections import Counter
import base64, zlib, time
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
k=pr[:,-1]; peak=(2*pr-J).max(axis=1)
ss=[]; ids=[]
for i,(a,b) in enumerate(layers):
    ix=np.flatnonzero(peak>=np.maximum(2*a,2*k+2*b-13))
    ss.extend(ix); ids.extend([i]*len(ix))
S=np.array(ss); ids=np.array(ids)
A,D=np.array(layers,dtype=np.int16)[ids].T
P=pr[S].T.copy(); K=P[-1]; h=K+D-A; F=P-A
Z=13-J[:,None]-K+P
cell=14*ids+K
N=len(ids); full=(1<<N)-1
def profile(mask):
    sizes=np.bincount(cell[mask],minlength=294).reshape(-1,14)
    return np.minimum(H,np.minimum(G,sizes).sum(axis=1))

# Treat the earlier anchor search as a cover. Only parameter pairs for
# which at least one of the 1,329 anchor inequalities fails are retained.
ab=np.array([(p,q) for p in range(2,487) for q in range(p,487)],dtype=np.int64)
ch=np.array([[C(n,i) for i in range(7)] for n in range(487)],dtype=np.int64)
ls=np.array([[L(n+2*i,i) for i in range(7)] for n in range(487)],dtype=np.int64)
p,q=ab.T
ww=np.stack([ch[p,a]*ch[q,b] for a,b in layers],axis=1)
prod=2*ls[p]*ls[q,::-1]; bb=prod.max(axis=1)
idx=np.flatnonzero(ww@H>bb)
ab,w,B,prod=ab[idx],ww[idx],bb[idx],prod[idx]
del ww
p,q=ab.T
roots=[]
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
                if live.size:
                    roots.append(((U,V,j,ell),v,cap,live))
assert len(roots)==555

# Exploit every threshold of the *one-sided* prefix test. For a barrier
# E, any x with F_x<=E is incompatible with every y with
# F_y<=J-1-E. Thus each clique avoids one entire side: a binary split,
# not a heuristic deletion. The other orientation uses suffix zeros.
# We initially use interval and one-hole barriers; each mask is exact.
barriers=[]
for j in range(1,14):
    for l in range(j,14):
        barriers.append(((1<<l)-1)^((1<<(j-1))-1))
for j in range(2,13):
    for z in range(j):
        barriers.append(((1<<(j+1))-1)^(1<<z))
barriers=sorted(set(barriers))
paths=[F,(Z-D)[::-1]]
origcuts=[]
for side,X in enumerate(paths):
    thresholds=[{c:bits(row<=c) for c in range(-7,21)} for row in X]
    def below(E):
        m=full
        for j,c in enumerate(E):
            m &= thresholds[j][int(c)]
        return m
    seen=set()
    for s in barriers:
        for a in range(5):
            E=pr[s]-a
            x,y=below(E),below(J-1-E)
            if not x or not y: continue
            assert not x&y
            pair=(min(x,y),max(x,y))
            if pair not in seen:
                origcuts.append(((side,s,a),x,y))
                seen.add(pair)
print("zero graph vertices / conflict biclique split library:",N,len(origcuts),flush=True)

# Branch upper certificates use an actual incompatible-class partition.
# Generate the closed graph once in a fixed reproducible vertex order.
# Layer weights are parameter dependent; the order is not.
priority=-(A+D).astype(int)*128-D
order=np.lexsort((S,ids,priority))
inv=np.empty(N,dtype=np.int32); inv[order]=np.arange(N)
def reord(m):
    raw=m.to_bytes((N+7)//8,"little")
    return bits(np.unpackbits(np.frombuffer(raw,dtype=np.uint8),bitorder="little")[order])
cuts=[(tag,reord(x),reord(y)) for tag,x,y in origcuts]
del origcuts
X=F[:,order]; Y=X-h[order]
hi=[{k:bits(row>=k) for k in range(-32,33)} for row in X]
hj=[{k:bits(row>=k) for k in range(-32,33)} for row in Y]
conf=[]
for f,g in zip(X.T.tolist(),Y.T.tolist()):
    m=0
    for j in range(14): m |= hi[j][j-f[j]] & hj[j][j-13-g[j]]
    conf.append(full^m)
assert sum(x.bit_count() for x in conf)//2==N*(N-1)//2-298004305
lid=ids[order].tolist()
lm=[bits(ids[order]==j) for j in range(21)]
topbad=[]
for r in range(7):
    for e in range(2):
        j=2*r+e
        topbad.append(bits(((P[j]<A+r)|(Z[j]<D+6-r))[order]))

@cache
def boundary(p,q,r):
    t=6-r; u=p+2*r; v=q+2*t+1; z=t+1
    return L(u,r)*L(v,t)+sum(C(u,i)*C(v,z)*max(i*v,z*u)//(u*v)
                              for i in range(r+1))
def coloring(m,W,cap):
    # Rebuild independent classes on THIS induced graph, including both
    # children after a split. Layers have separate pre-certified caps.
    cb=[bytearray((m.bit_count()+7)//8) for _ in layers]
    c=0
    while m:
        z=m
        while z:
            bit=z&-z; v=bit.bit_length()-1
            cb[lid[v]][c>>3] |= 1<<(c&7)
            m ^= bit
            z=(z^bit)&conf[v]
        c+=1
    colors=[int.from_bytes(b[:(c+7)//8],"little") for b in cb]
    orderw=sorted((i for i in range(21) if W[i] and cap[i]),key=lambda i:(-W[i],i))
    val=prev=dropped=union=0; T=[]
    for pos,i in enumerate(orderw):
        T.append(i); union |= colors[i]
        while T:
            pre=[0]
            for j in T: pre.append(pre[-1]|colors[j])
            suf=win=0; where=None; nu=union
            for z in range(len(T)-1,-1,-1):
                j=T[z]; u=pre[z]|suf
                gain=union.bit_count()-u.bit_count()-cap[j]
                if gain>win: win,where,nu=gain,z,u
                suf |= colors[j]
            if where is None: break
            dropped+=cap[T.pop(where)]; union=nu
        cur=min(prev+cap[i],dropped+union.bit_count())
        val+=(W[i]-(W[orderw[pos+1]] if pos+1<len(orderw) else 0))*cur
        prev=cur
    return val

# Try all 380 pairs near-tie first, but spend the branching budget on
# previously stubborn ones. A node limit produces OPEN, never CLOSED.
groups={}
for key,v,cap,live in roots:
    m=bits(v[order])
    for i in live: groups.setdefault(int(i),[]).append((key,m,tuple(map(int,cap))))
def proximity(i):
    vals=sorted(map(int,prod[i]),reverse=True)
    return Fraction(vals[0]-vals[1],vals[0])
difficult={(12,16),(9,12),(3,7),(6,8),(2,4),(3,4),(2,2),(5,12),(8,20),(3,16)}
priority_pairs=[i for i in sorted(groups,key=proximity) if tuple(ab[i]) in difficult]
priority_pairs += [i for i in sorted(groups,key=proximity) if i not in set(priority_pairs)]
proof=bytearray(); hist=Counter(); finished=[]; partial=[]
def put(z):
    z=int(z)
    while z>=128: proof.append((z&127)|128); z>>=7
    proof.append(z)
def search(m,cap,depth,allow):
    global visits
    visits+=1
    cp=tuple(min(c,(m&u).bit_count()) for c,u in zip(cap,lm))
    quick=sum(c*x for c,x in zip(cp,W))
    if quick<=target: return (0,),quick
    for t,bad in enumerate(topbad):
        if not (m&bad) and boundaries[t]<=target: return (1,t),boundaries[t]
    upper=coloring(m,W,cp)
    if upper<=target: return (2,),upper
    if depth==0 or visits>=allow or time.monotonic()-start>258:
        return None,upper
    # Scores select a split only; neither score nor floating point is
    # ever used to discard a branch. First shortlist by surviving count,
    # then compare cap-aware integer upper bounds of both children.
    probes=[]
    for t,(_,x,y) in enumerate(cuts):
        a=(m&x).bit_count(); b=(m&y).bit_count()
        if a and b: probes.append((min(a,b),a*b,-t))
    if not probes: return None,upper
    probes.sort(reverse=True)
    def quickloss(side):
        z=m&~side
        return quick-sum(W[i]*min(cp[i],(z&lm[i]).bit_count()) for i in relevant)
    choices=[]
    for _,__,neg in probes[:36]:
        t=-neg; _,x,y=cuts[t]
        ax,ay=quickloss(x),quickloss(y)
        choices.append((min(ax,ay),ax+ay,_, -t) if False else
                       (min(ax,ay),ax+ay,min((m&x).bit_count(),(m&y).bit_count()),-t))
    t=-max(choices)[-1]; _,x,y=cuts[t]
    a,ua=search(m&~x,cp,depth-1,allow)
    if a is None: return None,upper
    b,ub=search(m&~y,cp,depth-1,allow)
    if b is None: return None,upper
    return (3,t,a,b),min(upper,max(ua,ub))
def emit(tr):
    put(tr[0]); hist[tr[0]]+=1
    if tr[0] in (1,3): put(tr[1])
    if tr[0]==3: emit(tr[2]); emit(tr[3])

for i in priority_pairs:
    if time.monotonic()-start>253: break
    pp,qq=map(int,ab[i])
    W=tuple(map(int,w[i])); relevant=[j for j,z in enumerate(W) if z]
    feasible=0
    for j in relevant: feasible|=lm[j]
    target=int(B[i])
    boundaries=[boundary(qq,pp,6-r) if e else boundary(pp,qq,r)
                for r in range(7) for e in range(2)]
    zz=sorted(groups[i],key=lambda t:-sum(a*b for a,b in zip(W,t[2])))
    openkeys=[]; succeeded=0; nvis=0; peakbound=0
    for key,m,cap in zz:
        if time.monotonic()-start>258: break
        visits=0
        tr,up=search(m&feasible,cap,6,40)
        nvis+=visits
        peakbound=max(peakbound,up)
        if tr is None: openkeys.append((key,up))
        else:
            for z in (pp,qq,*key): put(z)
            emit(tr); succeeded+=1
    if succeeded==len(zz): finished.append((pp,qq))
    else: partial.append((pp,qq,len(zz)-succeeded))
    if len(finished)+len(partial)<=18:
        print("p,q,B,closed/total anchors,visited,largest bound:",
              pp,qq,target,succeeded,len(zz),nvis,peakbound,
              "open examples:",openkeys[:3],flush=True)

print("fully resolved pairs this pass:",len(finished),"first:",finished[:30])
print("partial:",partial[:24],"certificate node counts:",dict(hist))
# Each entry is (p,q,U,V,j,l,tree). In tree preorder: 0=layer sum,
# 1,t=virtual sextic containment, 2=deterministic coloring, 3,t=split
# avoiding side x then side y of cuts[t]. Branch generation is replayable.
enc=base64.b85encode(zlib.compress(proof,9)).decode()
print("certificate unsigned LEB128/zlib/base85 length",len(enc))
if len(enc)<=18000: print(enc)
else:
    import tempfile
    with tempfile.NamedTemporaryFile(prefix="slack13-biclique-",suffix=".zlib",delete=False) as out:
        out.write(zlib.compress(proof,9))
        print("full certificate:",out.name)
```
