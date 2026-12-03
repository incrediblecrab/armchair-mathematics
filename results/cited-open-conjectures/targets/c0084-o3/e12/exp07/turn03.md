```python
import ctypes.util, hashlib, importlib.util, itertools as it, json, shutil, time
from collections import Counter
from functools import lru_cache
import numpy as np

print("backends", [(s, bool(importlib.util.find_spec(s)), ctypes.util.find_library(s), shutil.which(s))
                   for s in ("islpy","isl","z3","cvc5")], flush=True)

E=(1,2,3); O=(0,0,0); H=(-1,-2,-3)
S=((-2,-1,3),(2,1,3),(1,3,2),(1,2,-3))
B=((1,1,0),O,O,O); N=((-1,-1,0),(1,-1,0),(0,1,-1),(0,0,1))
def act(h,v): return tuple(v[k-1] if k>0 else -v[-k-1] for k in h)
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def pos(r): return next(x for x in r if x)>0
F=sorted(tuple(a*b for a,b in zip(p,s)) for p in it.permutations(E) for s in it.product((-1,1),repeat=3))
ix={h:i for i,h in enumerate(F)}
roots=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]
cor=[tuple(x*(2 if dot(r,r)==1 else 1) for x in r) for r in roots]
R=np.array(roots,dtype=np.int16)
neg=np.array([[not pos(act(next(g for g in F if act(h,g)==E),r)) for r in roots] for h in F],dtype=np.int16)
@lru_cache(None)
def word(p,h):
    if (p,h)==(O,E): return ()
    for s in range(4):
        n=act(h,N[s]); k=int(s==0)-dot(p,n)
        if k<0 or (k==0 and not pos(n)):
            return word(add(p,act(h,B[s])),act(h,S[s]))+(s,)
    raise ArithmeticError((p,h))
def prod(w):
    p,h=O,E
    for s in w: p,h=add(p,act(h,B[s])),act(h,S[s])
    return p,h

cap=10; side=2*cap+3
points=[p for p in it.product(range(-cap,cap+1),repeat=3) if sum(map(abs,p))<=cap and sum(p)%2==0]
P=np.array(points,dtype=np.int16); pj={p:j for j,p in enumerate(points)}
length=np.abs((P@R.T)[None,:,:]-neg[:,None,:]).sum(axis=2,dtype=np.int16)
stride=(side**2,side,1)
addr=(P.astype(np.int32)+cap+1)@np.array(stride,dtype=np.int32)
nbyte=(side**3+7)//8
def pack(m):
    a=np.zeros(side**3,dtype=np.uint8); a[addr]=m
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes(nbyte,"little"),dtype=np.uint8),bitorder="little")[addr].astype(bool)
inside=pack(True); init=1<<int(addr[pj[O]])
steps=[]
for s in range(4):
    row=[]
    for h in F:
        n=act(h,N[s]); k=int(s==0)-P@np.array(n,dtype=np.int16)
        row.append((ix[act(h,S[s])],dot(act(h,B[s]),stride),pack((k>0)|((k==0)&pos(n)))))
    steps.append(row)
def ideal(w,reduced=True):
    rows=[0]*48; rows[ix[E]]=init
    for s in w:
        nxt=rows[:]
        for b,(i,d,g) in zip(rows,steps[s]):
            if reduced: b &= g
            nxt[i] |= b<<d if d>=0 else b>>-d
        rows=nxt
    assert all(not (b&~inside) for b in rows)
    return rows
def mask(rows): return np.stack([unpack(b) for b in rows])

fib=[]
for rr,dd in zip(roots,cor):
    r,d=np.array(rr),np.array(dd)
    M=np.eye(3,dtype=int)-np.outer(d,r)
    ref=tuple(int(a@np.arange(1,4)) for a in M)
    perm=np.array([ix[act(ref,h)] for h in F])
    c=next(i for i,x in enumerate(d) if x)
    u=P[:,c]//d[c]
    _,fid=np.unique(P-u[:,None]*d,axis=0,return_inverse=True)
    fid=fid.ravel(); o=np.lexsort((u,fid)); f=fid[o]
    assert np.all((np.diff(f)!=0)|(np.diff(u[o])==1))
    first=np.r_[0,np.flatnonzero(np.diff(f))+1]; last=np.r_[first[1:]-1,len(P)-1]
    fib.append((perm,fid,o,first,last,u,ref))
def degree(m):
    ans=np.zeros_like(length)
    for perm,fid,o,first,last,u,_ in fib:
        v=m[:,o]; st=v.copy(); en=v.copy()
        st[:,1:] &= ~v[:,:-1]; en[:,:-1] &= ~v[:,1:]
        st[:,first]=v[:,first]; en[:,last]=v[:,last]
        cnt=np.add.reduceat(en*(u[o]+1)-st*u[o],first,axis=1,dtype=np.int16)
        assert np.array_equal(cnt,np.add.reduceat(v,first,axis=1,dtype=np.int16))
        ans+=cnt[perm[:,None],fid]
    return ans
def sees(m):
    ans=np.zeros_like(m); ht=np.where(m,length,-1)
    for perm,fid,o,first,*_ in fib:
        mx=np.maximum.reduceat(ht[:,o],first,axis=1)
        ans |= mx[perm[:,None],fid]>length
    return ans
def histogram(D,posi):
    h,j=np.nonzero(D); ph,pj_=np.nonzero(posi); step=int(length.max())+2
    best=np.full(len(j),step)
    for perm,fid,*_ in fib:
        nf=int(fid.max())+1
        key=np.sort((ph*nf+fid[pj_])*step+length[ph,pj_])
        g=perm[h]*nf+fid[j]
        loc=np.searchsorted(key,g*step+length[h,j]+1)
        q=np.flatnonzero(loc<len(key))
        q=q[key[loc[q]]//step==g[q]]
        best[q]=np.minimum(best[q],key[loc[q]]%step-length[h[q],j[q]])
    assert np.all(best<step)
    return dict(sorted(Counter(best.tolist()).items()))
unit=[tuple(s*int(i==j) for i in range(3)) for j in range(3) for s in (-1,1)]
def scale(k,d): return tuple(k*x for x in d)
V=[scale(2,d) for d in unit]
def pad(rows):
    a=[0]*48
    for v in V:
        k=dot(v,stride)
        a=[x|(y<<k if k>=0 else y>>-k) for x,y in zip(a,rows)]
    return a
def delta(a,b): return sum((x^y).bit_count() for x,y in zip(a,b))
for d in unit:
    a=ideal(word(scale(2,d),E)); ds=[]
    for n in range(2,6):
        w=word(scale(2*n,d),E); b=ideal(w); ds.append(delta(b,pad(a))); a=b
    print("axial translation padding",d,"XOR sizes for powers 2..5",ds,flush=True)

parents=[((-a,-b,-c),5*a+3*b+c+9) for a in range(11)
         for b in range(a+1) for c in range(b+1) if not (a+b+c)%2]
def known(p,h,L):
    for q,l in parents:
        if (p,h)==(q,H): return True
        if l!=L+1: continue
        for d,f in zip(cor,fib):
            if act(f[-1],h)!=H: continue
            c=next(i for i,x in enumerate(d) if x)
            gap=q[c]-p[c]
            if gap%d[c]==0 and add(p,scale(gap//d[c],d))==q: return True
    return False

# Certificate encoding: ordered positive maximal generators of P union D.
# Verify their principal ideals regenerate that set, not just its cardinality.
def obj(h,j): return (points[j],F[h])
def certificate(p,h):
    w=word(p,h); L=len(w); rows=ideal(w); m=mask(rows); deg=degree(m)
    assert prod(w)==(p,h) and length[ix[h],pj[p]]==deg[ix[h],pj[p]]==L and np.all(deg[m]>=L)
    Pplus=m&(deg>L); D=m&~Pplus&sees(Pplus); K=Pplus|D
    bad=m&~K&sees(D)
    if bad.any():
        i,j=map(int,np.argwhere(bad)[0])
        assert rows==ideal(w,False)
        def nb(i,j):
            for r,(perm,fid,o,first,last,u,_) in enumerate(fib):
                g=int(perm[i])
                for z in np.flatnonzero(m[g]&(fid==fid[j])):
                    yield (r,int(R[r]@P[j]+u[z]-u[j]),g,int(z))
        def up(i,j): return [v for v in nb(i,j) if length[v[2],v[3]]>length[i,j]]
        _,_,a,b=next(v for v in up(i,j) if D[v[2],v[3]])
        _,_,c,d=next(v for v in up(a,b) if Pplus[v[2],v[3]])
        for lo,lj,hi,hj in [(i,j,a,b),(a,b,c,d)]:
            assert (ideal(word(*obj(hi,hj)),False)[lo]>>int(addr[lj]))&1
        def recount(i,j):
            n=sum(1 for _ in nb(i,j)); assert n==deg[i,j]; return n
        print("MODEL",p,h,w,L,obj(i,j),recount(i,j),obj(a,b),obj(c,d),recount(c,d),
              [(roots[r],k,obj(g,z),int(length[g,z]),recount(g,z)) for r,k,g,z in up(i,j)],flush=True)
        raise SystemExit
    gs=np.argwhere(K&~sees(K)); un=[0]*48
    for i,j in gs:
        assert Pplus[i,j]
        small=ideal(word(*obj(i,j)))
        un=[x|y for x,y in zip(un,small)]
    assert np.array_equal(mask(un),K)
    return [p,h,L,int(m.sum()),int(Pplus.sum()),int((m&~K).sum()),histogram(D,Pplus),
            [obj(i,j) for i,j in gs]]

start=time.monotonic(); stats={False:Counter(),True:Counter()}; hard=[]; digest=hashlib.sha256()
for d,h in it.product(unit,F):
    p=scale(8,d); rec=certificate(p,h)
    old=known(p,h,rec[2]); s=stats[old]; s["tops"]+=1
    for name,value in zip(("vertices","positive","undetected"),rec[3:6]): s[name]+=value
    for k,value in rec[6].items(): s["rise"+str(k)]+=value
    digest.update((json.dumps(rec,separators=(",",":"))+"\n").encode())
    if not old: hard.append((sum(v for k,v in rec[6].items() if k>1),sum(rec[6].values()),d,h,rec))
    if time.monotonic()-start>175: break
print("axial a=8", {str(k):dict(v) for k,v in stats.items()},"stream sha256",digest.hexdigest(),flush=True)
hard.sort(key=lambda t:(-t[0],-t[1],t[2],t[3]))
print("hardest fresh top certificate",json.dumps(hard[0][-1],separators=(",",":")),flush=True)

normals=np.array([x for x in it.product((-1,0,1),repeat=3) if any(x)],dtype=np.int16)
values=P@normals.T
d,h=hard[0][2:4]; prev=lastH=None
for n in range(1,6):
    w=word(scale(2*n,d),h); rows=ideal(w); m=mask(rows)
    assert np.array_equal(m,mask(ideal(w,False)))
    hi=np.stack([values[row].max(axis=0) if row.any() else np.full(26,-1000) for row in m])
    hull=np.all(values[None,:,:]<=hi[:,None,:],axis=2)
    print("ray",d,h,"n,L,size,empty_orientations,hull_excess,padding_XOR,support_increment_not_2",
          n,len(w),int(m.sum()),int((~m.any(axis=1)).sum()),int((hull&~m).sum()),
          None if prev is None else delta(rows,pad(prev)),
          None if lastH is None else int((hi-lastH!=2).sum()),flush=True)
    prev,lastH=rows,hi
```
