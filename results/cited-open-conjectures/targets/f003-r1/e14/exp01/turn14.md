```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import gcd, lcm
from random import Random
from time import monotonic
import base64, zlib
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

# Compute multiplication by the Fischer transposition class in the
# inverse-invariant class algebra. Its spectral projectors can recover
# ambient coefficients at powers, beyond the dihedral lower bounds.
start=monotonic()
sm=[[x ^ ((3<<i) if ((x>>i)^(x>>(i+1)))&1 else 0)
     for x in range(4096)] for i in range(11)]
g1=tuple(range(1,11))+(0,11); g2=list(range(12))
for c in ((2,6,10,7),(3,9,4,5)):
    for x,y in zip(c,c[1:]+c[:1]): g2[x]=y
pentads=set(combinations(range(11),5))
while pentads:
    b=min(pentads); orbit={b}; todo=[b]
    while todo:
        b=todo.pop()
        for g in (g1,g2):
            c=tuple(sorted(g[x] for x in b))
            if c not in orbit: orbit.add(c); todo.append(c)
    if len(orbit)==66: break
    pentads-=orbit
assert len(orbit)==66
half=[2048+sum(1<<x for x in b) for b in orbit]
witt=tuple(sorted(half+[4095^b for b in half]))
def coll(p,i): return tuple(sorted(sm[i][b] for b in p))
def oriented(p,i):
    a=[sm[i][b] for b in p[0]]
    return tuple(sorted(a)),p[1]^(sum(x>y for k,x in enumerate(a) for y in a[k+1:])%2)
pieces=[]; offset=0
for j,(base,move) in enumerate((
        (3,lambda b,i:sm[i][b]),((15,240,3840),coll),
        ((tuple(3<<(2*k) for k in range(6)),0),oriented),(witt,coll))):
    idx={base:0}; pts=[base]; rows=[]
    for p in pts:
        row=[]
        for i in range(11):
            q=move(p,i)
            if q not in idx: idx[q]=len(pts); pts.append(q)
            row.append(idx[q]+offset)
        rows.append(row)
    if j==0: internal=idx.copy()
    pieces.append(np.array(rows,np.int32).T)
    assert len(pts)==(66,5775,20790,5040)[j]
    offset+=len(pts)
S=np.concatenate(pieces,axis=1)
d=offset; ix=np.arange(d,dtype=np.int32)
def swap(i,j): return list(range(i,j))+list(reversed(range(i,j-1)))
def ev(w):
    g=ix
    for i in w: g=S[i,g]
    return g
hw=[[i] for i in (0,1,2,4,5,6,8,9,10)]
for i in (0,4): hw.append(sum((swap(i+k,i+4+k) for k in range(4)),[]))
H=np.array([ev(w) for w in hw])
reps=[0,5,66,67,71,87,112,120,334,479,968,5841,5843,5856,6010,6023,
      6382,6798,10411,26631,26676,26680]
qs=[0,84,66,12,71,87,566,365,334,6580,6010,5841,2120,6967,968,6023,
    6382,8716,27700,16750,26676,31460]
t=np.full(d,-1,np.int32); t[reps]=qs
cur=np.array(reps,np.int32)
while len(cur):
    ends=H[:,cur].ravel(); edges=np.flatnonzero(t[ends]<0)
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    t[nxt]=H[pick//len(cur),t[cur[pick%len(cur)]]]; cur=nxt
assert np.array_equal(t[t],ix) and all(np.array_equal(t[g],g[t]) for g in H)
gens=np.vstack((S,t)); anchors=[internal[3<<i] for i in range(11)]+[66]
adj=np.empty((d,(d+7)//8),np.uint8)
root=S[0]==ix; root[0]=False
adj[0]=np.packbits(root,bitorder="little")
seen=np.zeros(d,bool); seen[0]=True; cur=np.array([0],np.int32)
children=defaultdict(list)
while len(cur):
    ends=gens[:,cur].ravel(); edges=np.flatnonzero(~seen[ends])
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    if not len(nxt): break
    prev=cur[pick%len(cur)]; steps=pick//len(cur)
    for x,y,k in zip(nxt,prev,steps): children[int(y)].append((int(x),int(k)))
    for k,g in enumerate(gens):
        ids=np.flatnonzero(steps==k)
        for i in range(0,len(ids),32):
            z=ids[i:i+32]
            rows=np.unpackbits(adj[prev[z]],axis=1,count=d,bitorder="little")
            adj[nxt[z]]=np.packbits(rows[:,g],axis=1,bitorder="little")
    seen[nxt]=True; cur=nxt
assert seen.all()
def order(g):
    n=1
    for x in anchors:
        y=int(g[x]); k=1
        while y!=x: y=int(g[y]); k+=1
        n=lcm(n,k)
    return n
def inverse(g):
    p=np.empty_like(g); p[g]=ix
    return p
def power(g,n):
    r=ix
    while n:
        if n&1: r=g[r]
        n//=2
        if n: g=g[g]
    return r
@cache
def divs(n): return tuple(b for b in range(1,n+1) if n%b==0)
def profile(g,n):
    ll=np.full(d,n,np.int32)
    for b in reversed(divs(n)[:-1]): ll[power(g,b)==ix]=b
    mask=np.zeros(d,np.uint64); v=ix
    for j in range(1,n//2+1):
        v=g[v]
        bit=(((adj[ix,v>>3]>>(v&7))&1) & (ll>=2*j)).astype(np.uint64)
        mask|=bit<<np.uint64(j-1)
    z,c=np.unique((mask<<np.uint64(7))|ll.astype(np.uint64),return_counts=True)
    return tuple(sorted((int(k)&127,int(k)>>7,int(v)) for k,v in zip(z,c)))
@cache
def dec(l,m,k):
    ll=l//gcd(l,k); out=0
    for j in range(1,ll//2+1):
        b=(j*k)%l; b=min(b,l-b); out|=((m>>(b-1))&1)<<(j-1)
    return ll,out
def pp(P,k):
    a=Counter()
    for l,m,v in P: a[dec(l,m,k%l)]+=v
    return tuple((l,m,v) for (l,m),v in sorted(a.items()))
def parts(n,cap=12):
    if n==0: yield ()
    for k in range(min(n,cap),0,-1):
        for mu in parts(n-k,k): yield (k,)+mu

counts=dict(zip((1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,
                 23,24,26,27,28,30,35,36,39,42,60),
                (1,3,4,4,1,15,1,3,5,3,1,15,2,2,2,1,1,8,2,1,2,1,3,2,1,1,3,1,2,2,1,1)))
assert sum(counts.values())==95
mixed={6,12,18,24,36}
records={}; number=Counter(); sfusion=[]
def insert(n,P,g,sy):
    if (n,P) not in records:
        records[n,P]=g,sy
        number[n]+=1
        assert number[n]<=counts[n]
for mu in parts(12):
    n=lcm(*mu); w=[]; iw=[]; blocks=defaultdict(list); i=0; sy=[]
    for m in mu:
        cw=list(range(i,i+m-1)); w+=cw
        if cw: sy.append(ev(cw))
        for j in range(m//2): iw+=swap(i+j,i+m-1-j)
        blocks[m].append(i); i+=m
    for m,bs in blocks.items():
        for i,j in zip(bs,bs[1:]):
            sy.append(ev(sum((swap(i+k,j+k) for k in range(m)),[])))
    s=ev(w); P=profile(s,n); sfusion.append((n,P))
    insert(n,P,s,sy+[ev(iw)] if n>1 else list(gens))

wanted={6:[3,1],27:[1],28:[1],29:[6,3,2,1],49:[4,2,1],76:[3,1],
        88:[1],90:[1],105:[1],207:[2,1],231:[3,1],295:[1],487:[1],
        1226:[1],1322:[1],2797:[1]}
rng=Random(230010); pool=list(gens)+[inverse(x) for x in gens]
def update():
    i=rng.randrange(len(pool)); j=rng.randrange(len(pool)-1)
    if j>=i: j+=1
    p=pool[i]; q=pool[j]
    if rng.getrandbits(1): q=inverse(q)
    pool[i]=p[q] if rng.getrandbits(1) else q[p]
    return pool[i]
for _ in range(600): update()
invs=[ev(range(0,2*j,2)) for j in range(1,7)]
for trial in range(10000):
    update(); u=update(); i=rng.randrange(6); j=rng.randrange(6)
    if trial not in wanted and all(number[n]==counts[n] for n in counts if n not in mixed):
        if len(records)==95: break
        continue
    a=invs[i]; r=a[u[invs[j][inverse(u)]]]
    for e in wanted.get(trial,()):
        s=power(r,e); n=order(s); insert(n,profile(s,n),s,[r,a])
    for g,sy in ((u,[u]),(r,[r,a])):
        N=order(g)
        missing={n for n in divs(N) if n not in mixed and number[n]<counts[n]}
        if not missing: continue
        P=profile(g,N)
        for k in range(1,N+1):
            n=N//gcd(N,k)
            if n not in missing: continue
            Q=pp(P,k)
            if (n,Q) not in records: insert(n,Q,power(g,k),sy)
assert len(records)==95, number
keys=sorted(records); by={q:i for i,q in enumerate(keys)}
ss=[records[q][0] for q in keys]
F=np.array([by[q] for q in sfusion],np.uint8)
Powers=np.array([[by[n//gcd(n,k),pp(P,k)] for k in range(61)] for n,P in keys],np.uint8)

def feature(P,b,mode):
    if not mode: return sum(v for l,m,v in P if b%l==0)
    def test(l,m):
        a=b%l; a=min(a,l-a)
        return a!=0 and (m>>(a-1))&1
    return sum(v for l,m,v in P if test(l,m))
ch=[]
for n,P in keys:
    f=feature(P,1,0); val,rem=divmod(feature(P,1,1)-3510+9*(f-1),360)
    assert not rem
    ch.append((f,val))
def packed(a): return base64.b85encode(zlib.compress(a.tobytes(),9)).decode()
print("Power map (95x61 u1), S12 fusion (77 u1), (permutation,782) values (95x2 <i2):",
      packed(Powers),packed(F),packed(np.array(ch,dtype="<i2")),flush=True)

# Choose exact distinguishing features adaptively; a full profile is needed
# only if even all single-offset traces agree.
def tree(cand):
    if len(cand)==1: return cand[0]
    n=keys[cand[0]][0]; best=None
    for mode in (0,1):
        for b in (divs(n)[:-1] if not mode else range(1,n//2+1)):
            sep=defaultdict(list)
            for i in cand: sep[feature(keys[i][1],b,mode)].append(i)
            if len(sep)==1: continue
            cost=(1+0.38*(b.bit_length()+b.bit_count()-2)+4.0*mode)
            score=(len(cand)**2-sum(len(v)**2 for v in sep.values()))/cost
            if best is None or score>best[0]: best=score,b,mode,sep
    if best is None: return None
    _,b,mode,sep=best
    return b,mode,{x:tree(v) for x,v in sep.items()}
trees={n:tree([i for i,(m,P) in enumerate(keys) if m==n]) for n in counts}
def classify(g):
    n=order(g); node=trees[n]
    while isinstance(node,tuple):
        b,mode,sep=node
        h=g if b==1 else power(g,b)
        v=int(((adj[ix,h>>3]>>(h&7))&1).sum()) if mode else int(np.count_nonzero(h==ix))
        node=sep[v]
    return by[n,profile(g,n)] if node is None else node
assert all(classify(s)==i for i,s in enumerate(ss))

# Compress transposition targets by a verified subgroup taking the
# source to itself or its inverse. Each inverse-pair bin is a valid target.
tasks=defaultdict(list); total=np.zeros(95,np.int32)
for i,q in enumerate(keys):
    s,sy=records[q]; si=inverse(s)
    assert all(np.array_equal(h[s],s[h]) or np.array_equal(h[s],si[h]) for h in sy)
    v=np.concatenate(sy)
    graph=coo_matrix((np.ones(len(v),np.int8),(np.tile(ix,len(sy)),v)),shape=(d,d)).tocsr()
    cnt,ids=connected_components(graph,directed=False)
    _,roots,weights=np.unique(ids,return_index=True,return_counts=True)
    total[i]=cnt
    for x,w in zip(roots,weights): tasks[int(x)].append((i,int(w)))
print("Orbit representative products:",int(total.sum()),"setup seconds",int(monotonic()-start),flush=True)

M=np.zeros((95,95),np.uint16)
done=np.zeros(95,np.int32)
def visit(x,T):
    for i,w in tasks.get(x,()):
        M[i,classify(ss[i][T])]+=w
        done[i]+=1
    for y,k in children.get(x,()):
        z=gens[k]; visit(y,z[T[z]])
visit(0,S[0])
assert np.array_equal(done,total) and np.all(M.sum(axis=1)==d)
sizes={0:1}; todo=[0]
while todo:
    i=todo.pop()
    for jj in np.flatnonzero(M[i]):
        j=int(jj); v,rem=divmod(sizes[i]*int(M[i,j]),int(M[j,i]))
        assert not rem
        if j in sizes: assert sizes[j]==v
        else: sizes[j]=v; todo.append(j)
G=4089470473293004800
assert len(sizes)==95 and sum(sizes.values())==G
print("Class algebra M: zlib/base85 row-major 95x95 <u2",packed(M.astype("<u2")),flush=True)
print("Centralizer orders for inverse bins (G/bin size, i.e. half centralizer for a split pair):",
      [G//sizes[i] for i in range(95)])
print("Completed in",int(monotonic()-start),"seconds.")
```
