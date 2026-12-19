```python
from itertools import product, combinations
from math import comb, gcd
from collections import Counter, defaultdict
from fractions import Fraction
import base64, zlib, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

start = time.monotonic()
def log(*x):
    print(round(time.monotonic()-start,1), *x, flush=True)
def pack(x):
    return base64.b64encode(zlib.compress(np.ascontiguousarray(x).tobytes(),9)).decode()
def components(left,right,n):
    return connected_components(coo_matrix((np.ones(len(left),bool),(left,right)),
                                           shape=(n,n)), directed=False)[1]

# Rebuild in this run; emit the small amount of data needed for an independent restart.
roots = set(product((-1,1), repeat=4))
for k in (1,2):
    for js in combinations(range(4),k):
        for ss in product((-2,2),repeat=k):
            v = [0]*4
            for j,s in zip(js,ss): v[j]=s
            roots.add(tuple(v))
roots=sorted(roots)
idx={v:i for i,v in enumerate(roots)}
A=[(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
def plus(a,b,n=1): return tuple(x+n*y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def rootelt(a):
    x,y,z,t=a
    c=((x+y)//2,(2*x+y+z)//2,(3*x+y+z+t)//2,x)
    h=sum((c[j]*dot(A[j],A[j])//dot(a,a)%2)<<(48+j) for j in range(4))
    m=[]
    for j,b in enumerate(roots):
        v=1<<j
        if b==neg(a): v^=h^(1<<idx[a])
        elif b!=a:
            p=0
            while plus(b,a,-p-1) in idx: p+=1
            r=1
            while plus(b,a,r) in idx:
                if comb(p+r,r)%2: v^=1<<idx[plus(b,a,r)]
                r+=1
        m.append(v)
    return m+[(1<<(48+j))^((2*dot(a,w)//dot(w,w)%2)<<idx[a]) for j,w in enumerate(A)]
def act(m,v):
    y=0
    while v:
        t=v&-v
        y^=m[t.bit_length()-1]
        v^=t
    return y
def mul(*ms):
    r=ms[-1]
    for m in reversed(ms[:-1]): r=[act(m,v) for v in r]
    return r
xp=list(map(rootelt,A))
w=[mul(m,rootelt(neg(a)),m) for a,m in zip(A,xp)]
ms=[mul(xp[0],xp[3]),mul(xp[1],xp[2],rootelt(plus(A[1],A[2]))),
    mul(w[0],w[3]),mul(w[1],w[2],w[1],w[2])]
v=1<<idx[(2,2,0,0)]
log("matrix columns <u8:",pack(np.array(ms,dtype="<u8")),"initial vector:",v)
points,d=[v],{v:0}
for v in points:
    for m in ms:
        z=act(m,v)
        if z not in d:
            d[z]=len(points); points.append(z)
assert len(d)==1755
P=np.array([[d[act(m,v)] for v in points] for m in ms],dtype=np.int16)
pinv=np.argsort(P,axis=1).astype(np.int16)
I=np.arange(1755,dtype=np.int16)
rng=np.random.default_rng(4060)
pool=[*P,*pinv]
def rand():
    u=I
    for j in rng.integers(8,size=34): u=pool[j][u]
    return u
def powers(h,I):
    pp=[I,h]
    while not np.array_equal(pp[-1],I):
        pp.append(h[pp[-1]])
        assert len(pp)<130
    return pp
invol={}
for _ in range(450):
    u=rand(); pp=powers(u,I); o=len(pp)-1
    if o==13: a=u
    if o%2==0:
        b=pp[o//2]; invol[int(sum(b==I))]=b
lab=np.full(1755,-1,dtype=np.int16)
for k,i in enumerate(np.flatnonzero(np.min(powers(a,I)[:-1],axis=0)==I)):
    j=i
    while lab[j]<0: lab[j]=k; j=a[j]
assert lab.max()==134
for it in range(3000):
    u=rand(); b=u[list(invol.values())[it%len(invol)][np.argsort(u)]]
    part=components(lab,lab[b],135)[lab]
    if sorted(Counter(part).values())==[390,390,975]:
        mask=np.bincount(part)[part]==390
        break
else: raise RuntimeError("no subgroup")
log("X mask, big-endian packbits:",pack(np.packbits(mask)))
masks,seen,rows=[mask],{np.packbits(mask).tobytes():0},[]
for m in masks:
    row=[]
    for p in pinv:
        t=m[p]; key=np.packbits(t).tobytes()
        if key not in seen:
            seen[key]=len(masks); masks.append(t)
        row.append(seen[key])
    rows.append(row)
assert len(seen)==2304
B=np.array(masks); Q=np.array(rows,dtype=np.int16).T
Y=1756; n=4060
S=np.concatenate((np.zeros((4,1),dtype=np.int16),1+P,Y+Q),axis=1)
J=np.arange(n,dtype=np.int16)
HS=35942400; GS=HS*4060

def trans(S,r):
    n=S.shape[1]; ident=np.arange(n,dtype=np.int16)
    T=np.empty((n,n),dtype=np.int16); T[r]=ident
    todo=[r]; known=np.zeros(n,bool); known[r]=True
    for v in todo:
        for p in S:
            w=int(p[v])
            if not known[w]:
                known[w]=True; todo.append(w); T[w]=p[T[v]]
    return T,todo

# List the 20,480 elements of H fixing point 0 of X. Then every
# element of H is uniquely T[i] K[j], with no large group enumeration.
T,orb=trans(P,0); V=np.argsort(T,axis=1).astype(np.int16)
ks=[]
for _ in range(10):
    i=int(rng.integers(1755)); p=P[rng.integers(4)]
    ks.append(V[p[i]][p[T[i]]])
tag=rng.choice(1755,12,replace=False)
K=[I]; kt={I[tag].tobytes()}
for u in K:
    for p in ks:
        s=p[u[tag]].tobytes()
        if s not in kt:
            kt.add(s); K.append(p[u])
assert len(K)*1755==HS, len(K)
K=np.array(K)
base=[0]; keep=np.ones(len(K),bool)
for b in tag:
    if np.count_nonzero(keep)==1: break
    base.append(b); keep &= K[:,b]==b
assert np.count_nonzero(keep)==1
log("H order/base",len(orb)*len(K),base)

def conjugators(x,y):
    # Test h*x=y*h at each base point; first enumerate only h satisfying it at 0.
    images=K[:,x[0]]
    order=np.argsort(images)
    c=np.bincount(images,minlength=1755)
    off=np.cumsum(c)-c
    dest=V[I,y]; counts=c[dest]
    ii=np.repeat(I,counts)
    kk=order[np.repeat(off[dest]-(np.cumsum(counts)-counts),counts)+np.arange(len(ii))]
    for b in base[1:]:
        ok=T[ii,K[kk,x[b]]]==y[T[ii,K[kk,b]]]
        ii,kk=ii[ok],kk[ok]
    return len(ii)

def fprint(pp,o):
    return tuple((d,int(np.count_nonzero(pp[d]==J)),int(np.count_nonzero(pp[d][1:Y]==J[1:Y])))
                 for d in range(1,o+1) if o%d==0)
classes=defaultdict(list); attempts=Counter()
records=[(1,4060,1755,0,HS,1,"id",())]
mass=1
rng=np.random.default_rng(4061)
for trial in range(2200):
    word=rng.integers(4,size=24)
    u=J
    for i in word: u=S[i][u]
    pp=powers(u,J); o=len(pp)-1
    ws="".join(map(str,word)); parity=np.count_nonzero(word==1)%2
    for e in range(1,o):
        v=pp[e]; order=o//gcd(o,e)
        if v[1]==1: continue
        vals=[pp[(e*j)%o] for j in range(order+1)]
        fp=fprint(vals,order); sign=(e*parity)%2
        key=(sign,fp)
        if attempts[key]>=16+(trial//350)*3: continue
        attempts[key]+=1
        vx=v[1:Y]-1
        if any(conjugators(vx,prev) for prev in classes[key]): continue
        c=conjugators(vx,vx)
        assert c and HS%c==0
        size=HS//c; mass+=size
        assert mass<=HS
        records.append((order,fp[0][1],fp[0][2],sign,c,size,ws+"^"+str(e),fp))
        classes[key].append(vx.copy())
    if mass==HS: break
log("H tally",mass,HS,"trial",trial)
assert mass==HS
assert sum(r[5] for r in records if r[3])==HS//2
delta=1-sum(Fraction(size,HS*fix) for _,fix,_,_,_,size,_,_ in records)
log("EXACT DELTA",delta,"D",delta*GS,"325D-89|Ru|",(325*delta-89)*GS)
for r in sorted(records):
    print("H class (order,fix,fixX,outer,centralizer,size,word):",r[:-1])
print("Ru cycle-type overlap (order, #fixed at proper divisor powers):",flush=True)
patterns=defaultdict(set)
for o,f,fx,s,c,size,word,fp in records:
    patterns[o,tuple(v for d,v,_ in fp if d<o)].add(s)
for key,ss in sorted(patterns.items()): print(key,ss)
forced=sum(Fraction(r[5],HS*r[1]) for r in records if
           patterns[r[0],tuple(v for d,v,_ in r[-1] if d<r[0])]=={1})
log("outer-only mass certified by cycle type:",forced)

# Build the unique candidate rank-three graph and find an automorphism moving 0.
def orbits(T,todo):
    labels=np.arange(n)
    for v in rng.permutation(todo):
        for p in S:
            w=p[v]; s=np.argsort(T[w])[p[T[v]]]
            ls=labels[s]
            if not np.array_equal(labels,ls):
                labels=components(labels,ls,labels.max()+1)[labels]
    return labels
T,todo=trans(S,1)
lx=orbits(T,todo)[1:Y]
cx=np.bincount(lx)
log("X subdegrees",sorted(cx[cx>0]))
M=np.zeros((1755,1755),bool)
nbr=1+np.flatnonzero(np.isin(cx[lx],[10,80,640]))
for v in todo: M[v-1,T[v,nbr]-1]=True
assert np.array_equal(M,M.T)
T,todo=trans(S,Y)
ly=orbits(T,todo)[Y:]
oo=[np.flatnonzero(ly==j) for j in np.unique(ly) if j!=ly[0]]
oo.sort(key=len,reverse=True)
log("Y subdegrees",list(map(len,oo)))
target=780-50*B[0].astype(int)-M[:,B[0]].sum(axis=1)
weights=np.array([B[o].sum(axis=0) for o in oo],dtype=int)
suffix=np.cumsum(weights[::-1],axis=0)[::-1]
sol=[]
def search(j,k,rem,chosen):
    if k==0:
        if np.all(rem==0): sol.append(chosen)
    elif j<len(oo) and np.all(suffix[j]>=rem):
        search(j+1,k,rem,chosen)
        if k>=len(oo[j]) and np.all(rem>=weights[j]):
            search(j+1,k-len(oo[j]),rem-weights[j],chosen+[j])
search(0,975,target,[])
log("Y row solutions",sol)
G=np.zeros((n,n),bool)
G[0,1:Y]=G[1:Y,0]=True
G[1:Y,1:Y]=M; G[Y:,1:Y]=B; G[1:Y,Y:]=B.T
good=[]
for q in sol:
    G[Y:,Y:]=False
    sub=Y+np.concatenate([oo[j] for j in q])
    for v in todo: G[v,T[v,sub]]=True
    if not np.array_equal(G,G.T) or not np.all(G.sum(axis=1)==1755): continue
    for v in (0,1,Y):
        expected=780-50*G[v].astype(int); expected[v]=1755
        if not np.array_equal(G[G[v]].sum(axis=0),expected): break
    else: good.append(G.copy())
log("strongly regular completions",len(good))
del T

# Use a reproducible short word of order 13 for a compact outside generator.
for length in range(2,12):
    for word in product(range(4),repeat=length):
        u=J
        for j in word: u=S[j][u]
        ap=powers(u,J)
        if len(ap)==14: break
    else: continue
    break
a=ap[1]; fixed=np.flatnonzero(a==J)
reps=np.flatnonzero(np.min(ap[:-1],axis=0)==J)
reps13=np.setdiff1d(reps,fixed)
log("13 word",word,"fixed",fixed.tolist())

def extend(G,src,dst):
    u,v=np.array(src),np.array(dst)
    colors=np.zeros((2,n),np.int32)
    colors[0,u]=colors[1,v]=np.arange(1,len(u)+1)
    old=0
    for _ in range(12):
        def keys(i,w):
            return np.column_stack((colors[i].view(np.uint8).reshape(n,4),
                                    np.packbits(G[w].T,axis=1)))
        raw=np.ascontiguousarray(np.vstack((keys(0,u),keys(1,v))))
        raw=raw.view(np.dtype((np.void,raw.shape[1]))).ravel()
        _,inv=np.unique(raw,return_inverse=True)
        colors=inv.reshape(2,n).astype(np.int32)
        m=int(colors.max())+1
        c=np.bincount(colors[0],minlength=m)
        if not np.array_equal(c,np.bincount(colors[1],minlength=m)): return None
        if m==n:
            t=np.argsort(colors[1])[colors[0]].astype(np.int16)
            return t if np.array_equal(G,G[np.ix_(t,t)]) else None
        one=np.flatnonzero(c==1)
        if len(one)<=old: return None
        old=len(one)
        if len(one)>192: one=one[:192]
        ix=np.empty((2,m),int)
        for i in (0,1): ix[i,colors[i]]=J
        u,v=ix[:,one]
    return None

found=False
for gi,G in enumerate(good):
    y=int(fixed[1])
    def sig(v,base,k):
        return tuple([int(G[base,v])]+[int(G[v,ap[j*k%13][v]]) for j in range(1,7)])
    hits=Counter(sig(v,0,1) for v in reps13)
    seeds=sorted(reps13,key=lambda v:hits[sig(v,0,1)])
    for k in range(1,13):
        targets=defaultdict(list)
        for w in reps13: targets[sig(w,y,k)].append(w)
        for seed in seeds[:32]:
            src=[0]+[int(ap[j][seed]) for j in range(13)]
            for w in targets[sig(seed,0,1)]:
                dst=[y]+[int(ap[k*j%13][w]) for j in range(13)]
                t=extend(G,src,dst)
                if t is not None and np.array_equal(t[a],ap[k][t]):
                    assert t[0]==y
                    log("outside generator: completion, k, seed, target",gi,k,int(seed),int(w))
                    log("t[reps] <u2:",pack(np.array(t[reps],dtype="<u2")))
                    found=True; break
            if found: break
        if found: break
    if found: break
log("outside generator recovered:",found)
```
