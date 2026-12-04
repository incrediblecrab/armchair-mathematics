```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import lcm
from random import Random
import numpy as np

# Compute AMBIENT coefficients, not just lower bounds, using the Fischer
# transposition class D. M[i,j] counts x in D such that s_i*x belongs to
# class j. Since x=x^-1, |C_i| M[i,j] = |C_j| M[j,i]. This recovers
# class sizes in the component of the identity without a character table.
# Then k_i(x) = |C_i| M[i,i]/|D| for every fixed x in D.

sm=[[x ^ ((3<<i) if ((x>>i)^(x>>(i+1)))&1 else 0)
     for x in range(4096)] for i in range(11)]
g1=tuple(range(1,11))+(0,11)
g2=list(range(12))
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
gens=np.vstack((S,t))
anchors=[internal[3<<i] for i in range(11)]+[66]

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
def divs(n): return [b for b in range(1,n) if n%b==0]
def profile(g,n):
    ll=np.full(d,n,np.int32)
    for b in reversed(divs(n)): ll[power(g,b)==ix]=b
    mask=np.zeros(d,np.uint64); v=ix
    for j in range(1,n//2+1):
        v=g[v]
        bit=(((adj[ix,v>>3]>>(v&7))&1) & (ll>=2*j)).astype(np.uint64)
        mask|=bit<<np.uint64(j-1)
    z,c=np.unique((mask<<np.uint64(7))|ll.astype(np.uint64),return_counts=True)
    return tuple(sorted((int(k)&127,int(k)>>7,int(v)) for k,v in zip(z,c)))
def parts(n,cap=12):
    if n==0: yield ()
    for k in range(min(n,cap),0,-1):
        for mu in parts(n-k,k): yield (k,)+mu

targets={1,2,3,6,12,18,24,36}
records={}
def register(s,sym,src):
    n=order(s); P=profile(s,n)
    for h in sym:
        assert np.array_equal(h[s],s[h]) or np.array_equal(h[s],inverse(s)[h])
    records.setdefault((n,P),(s,sym,src))

for mu in parts(12):
    n=lcm(*mu)
    if n not in targets: continue
    w=[]; iw=[]; blocks=defaultdict(list); i=0; sy=[]
    for m in mu:
        cw=list(range(i,i+m-1)); w+=cw
        if cw: sy.append(ev(cw))
        for j in range(m//2): iw+=swap(i+j,i+m-1-j)
        blocks[m].append(i); i+=m
    for m,bs in blocks.items():
        for i,j in zip(bs,bs[1:]):
            sy.append(ev(sum((swap(i+k,j+k) for k in range(m)),[])))
    register(ev(w),sy+[ev(iw)],("S",mu))

# Replay just the additional dihedral certificates from turn 11.
wanted={6:[3,1],27:[1],28:[1],29:[6,3,2,1],49:[4,2,1],
        76:[3,1],88:[1],90:[1],105:[1],207:[2,1],
        231:[3,1],295:[1],487:[1],1226:[1],1322:[1],2797:[1]}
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
for trial in range(2798):
    update(); u=update(); i=rng.randrange(6); j=rng.randrange(6)
    if trial not in wanted: continue
    a=invs[i]; r=a[u[invs[j][inverse(u)]]]
    for e in wanted[trial]: register(power(r,e),[r,a],("D",trial,i+1,j+1,e))

keys=sorted(records)
assert all(sum(m==n for m,P in keys)==v for n,v in
           [(6,15),(12,15),(18,8),(24,3),(36,2)])
labels={key:(key[0],1+sum(n==key[0] for n,P in keys[:i]))
        for i,key in enumerate(keys)}
lookup=defaultdict(list)
for i,(n,P) in enumerate(keys):
    sig=tuple(sum(v for l,m,v in P if b%l==0) for b in divs(n))
    lookup[n,sig].append(i)

# At each row, quotient D by known centralizers and inverters. Inverting
# the source preserves the target class for these real target classes:
# s^-1*x is conjugate to (s*x)^-1. All S12 sources are real and each
# remaining source used here comes with an explicitly verified inverter.
tasks=defaultdict(list)
for i,key in enumerate(keys):
    s,sy,_=records[key]
    gg=np.stack(sy)
    unseen=np.ones(d,bool)
    for x in range(d):
        if not unseen[x]: continue
        unseen[x]=False; cur=np.array([x],np.int32); size=1
        while len(cur):
            ends=gg[:,cur].ravel()
            cur=np.unique(ends[unseen[ends]])
            unseen[cur]=False; size+=len(cur)
        tasks[x].append((i,size))
assert sum(v for ll in tasks.values() for _,v in ll)==d*len(keys)
print("Rows, weighted orbit representatives, distinct transpositions needed:",
      len(keys),sum(map(len,tasks.values())),len(tasks),flush=True)

M=[[0]*len(keys) for _ in keys]
ss=[records[k][0] for k in keys]
def visit(x,T):
    for i,w in tasks.get(x,()):
        g=ss[i][T]; n=order(g)
        if n not in targets: continue
        sig=tuple(int(np.count_nonzero(power(g,b)==ix)) for b in divs(n))
        hits=lookup.get((n,sig),())
        if len(hits)>1:
            P=profile(g,n)
            hits=[j for j in hits if keys[j][1]==P]
        if hits:
            assert len(hits)==1
            M[i][hits[0]]+=w
    for y,k in children.get(x,()):
        z=gens[k]; visit(y,z[T[z]])
visit(0,S[0])

# Start with the known size 1 of the identity class; the S3 x Omega7
# result independently seeds a component if identity is disconnected.
sizes={}; queue=deque()
def seed(i,v):
    if i in sizes: assert sizes[i]==v
    else: sizes[i]=Fraction(v); queue.append(i)
def propagate():
    while queue:
        i=queue.popleft()
        for j in range(len(keys)):
            assert bool(M[i][j])==bool(M[j][i])
            if M[i][j]: seed(j,sizes[i]*M[i][j]/M[j][i])
G=4089470473293004800
seed(0,1); propagate()
print("Class sizes reached from identity alone:",len(sizes),"/",len(keys))
for i,(n,P) in enumerate(keys):
    f=sum(v for l,m,v in P if l==1)
    if n==6 and f==127: seed(i,G//39191040)
propagate()

for i,(n,P) in enumerate(keys):
    if n<=3: continue
    tag=labels[n,P]
    fixed=sum(v for l,m,v in P if l==1)
    trans_power=(sum(v for l,m,v in P if (n//2)%l==0)==3511)
    if i not in sizes:
        print(tag,"no class size certified; Mii",M[i][i]); continue
    sz=sizes[i]
    k=sz*M[i][i]/d
    assert sz.denominator==k.denominator==1 and G%int(sz)==0
    assert fixed==0 or k>=0
    print(tag,"centralizer",G//int(sz),"Mii",M[i][i],
          "exact ambient k(D)",int(k),"|D intersect H|",fixed,
          "power exponent" if trans_power else "not a power",
          n//2 if trans_power else "")
print("Rows with certified sizes:",len(sizes),"/",len(keys))
```
