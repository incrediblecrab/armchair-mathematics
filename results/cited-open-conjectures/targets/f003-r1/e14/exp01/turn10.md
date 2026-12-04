```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, lcm
from random import Random
import numpy as np

# Rebuild the unique Fischer action from turn 9. Point numbering is BFS
# in generator order; no files or character tables are needed.
sm = [[x ^ ((3 << i) if ((x >> i) ^ (x >> (i+1))) & 1 else 0)
       for x in range(4096)] for i in range(11)]
g1 = tuple(range(1,11)) + (0,11)
g2 = list(range(12))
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
    ends=H[:,cur].ravel()
    edges=np.flatnonzero(t[ends]<0)
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    t[nxt]=H[pick//len(cur),t[cur[pick%len(cur)]]]; cur=nxt
assert min(t)>=0 and np.array_equal(t[t],ix)
assert all(np.array_equal(t[g],g[t]) for g in H)
gens=np.vstack((S,t))
anchors=[internal[3<<i] for i in range(11)]+[66]

# A second exact ambient character. Transport the 3510 neighbors of
# vertex 0 along a Schreier tree; store one bit per adjacency. The graph
# eigenvalues on the nonconstant subspace are 351 and -9, so tr(A*g)
# and the number of fixed vertices give the 782-dimensional trace.
adj=np.empty((d,(d+7)//8),np.uint8)
root=S[0]==ix; root[0]=False
assert int(root.sum())==3510
adj[0]=np.packbits(root,bitorder="little")
seen=np.zeros(d,bool); seen[0]=True; cur=np.array([0],np.int32)
while len(cur):
    ends=gens[:,cur].ravel()
    edges=np.flatnonzero(~seen[ends])
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    if not len(nxt): break
    prev=cur[pick%len(cur)]; steps=pick//len(cur)
    for k,g in enumerate(gens):
        ids=np.flatnonzero(steps==k)
        for start in range(0,len(ids),32):
            z=ids[start:start+32]
            rows=np.unpackbits(adj[prev[z]],axis=1,count=d,bitorder="little")
            adj[nxt[z]]=np.packbits(rows[:,g],axis=1,bitorder="little")
    seen[nxt]=True; cur=nxt
assert seen.all()
def chars(g):
    f=int(np.count_nonzero(g==ix))
    tr=int(((adj[ix,g>>3]>>(g&7))&1).sum())
    a,r=divmod(tr-3510+9*(f-1),360)
    assert r==0
    return (f,a)
assert chars(ix)==(31671,782)

def order(g):
    # Fixing these 12 labels centralizes every generator of Fi23.
    n=1
    for x in anchors:
        y=int(g[x]); k=1
        while y!=x: y=int(g[y]); k+=1
        n=lcm(n,k)
    return n
def power(g,n):
    r=ix
    while n:
        if n&1: r=g[r]
        n//=2
        if n: g=g[g]
    return r
def inverse(g):
    b=np.empty_like(g); b[g]=ix
    return b
def parts(n,cap=12):
    if n==0: yield ()
    for k in range(min(n,cap),0,-1):
        for mu in parts(n-k,k): yield (k,)+mu
def s12(mu):
    w=[]; i=0
    for m in mu:
        w.extend(range(i,i+m-1)); i+=m
    return ev(w)
def mixed(n):
    if n%6: return False
    for p in (2,3):
        while n%p==0: n//=p
    return n==1
def divisors(n): return [b for b in range(1,n+1) if n%b==0]
def signature(g,n):
    return tuple(chars(power(g,b)) for b in divisors(n)[:-1])

old=defaultdict(list)
for mu in parts(12):
    n=lcm(*mu)
    if not mixed(n): continue
    g=s12(mu)
    assert order(g)==n
    old[n,signature(g,n)].append(".".join(map(str,mu)))
print("S12 fusion constraints with both characters, by order:",
      sorted(Counter(n for n,sg in old).items()))
for (n,sg),src in sorted(old.items()):
    print("S",n,sg,src)
print("Order-three powers, (number of 3-cycles, fixed points, trace 782):",
      [(j,*chars(s12((3,)*j+(1,)*(12-3*j)))) for j in range(1,5)],flush=True)

# Product replacement avoids the short adjacent-transposition walks of
# turn 9. Every trial is reproducible and is verified in the explicit
# permutation representation. Sampling frequencies are NOT class sizes.
rng=Random(230010)
pool=list(gens)+[inverse(x) for x in gens]
def update():
    i=rng.randrange(len(pool)); j=rng.randrange(len(pool)-1)
    if j>=i: j+=1
    p=pool[i]; q=pool[j]
    if rng.getrandbits(1): q=inverse(q)
    pool[i]=p[q] if rng.getrandbits(1) else q[p]
    return pool[i]
for _ in range(600): update()
invs=[ev(range(0,2*j,2)) for j in range(1,7)]
assert all(np.array_equal(a[a],ix) for a in invs)
witness={}; generic={}; orders=Counter()
for trial in range(3072):
    update(); g=update()
    i=rng.randrange(6); j=rng.randrange(6)
    a=invs[i]; b=g[invs[j][inverse(g)]]; r=a[b]
    for tag,v in (("dihedral",r),("generic",g)):
        N=order(v)
        orders[tag,N]+=1
        ds=divisors(N)
        targets=[n for n in ds if mixed(n)]
        if not targets: continue
        # Compute each power character only once per sampled element.
        vals={k:chars(power(v,k)) for k in ds[:-1]
              if any(k%(N//n)==0 for n in targets)}
        for n in targets:
            e=N//n
            sg=tuple(vals[e*k] for k in divisors(n)[:-1])
            key=(n,sg)
            if tag=="generic":
                generic.setdefault(key,(trial,e)); continue
            if key in witness: continue
            s=power(r,e); c=inverse(s); h=s[s]
            assert order(s)==n and np.array_equal(power(s,n),ix)
            assert np.array_equal(a[s[a]],c) and np.array_equal(c[h],s)
            assert not np.array_equal(c,s) and not np.array_equal(h,ix)
            # Exact coefficient in <a,s>, where s has class {s,s^-1}.
            assert sum(any(np.array_equal(x[h],y) for y in (s,c)) for x in (s,c))==1
            witness[key]=(trial,i+1,j+1,e)

print("Distinct signatures: S12 / dihedral sample / generic sample / union")
for n in sorted({k[0] for k in set(old)|set(witness)|set(generic)}):
    print(n,*[sum(k[0]==n for k in x)
              for x in (old,witness,generic,set(old)|set(witness)|set(generic))])
print("Outside S12 signatures. D=(trial,i,j,e) certifies k_<a,s>(s^2)=1;"
      " G=(trial,e) only identifies an element; matching signatures do not prove fusion.")
for key in sorted((set(witness)|set(generic))-set(old)):
    print(key,"D",witness.get(key),"G",generic.get(key))
```
