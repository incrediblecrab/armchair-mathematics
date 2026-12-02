```python
import itertools as I, collections as C, functools, time, hashlib
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

start=time.monotonic()
forests=[
 ((7,0),(8,0),(9,1),(10,1),(10,2),(11,2),(11,3),(12,3),(12,4),(13,5),(13,6)),
 ((7,0),(7,1),(8,0),(9,2),(9,3),(10,2),(11,4),(11,6),(12,5),(13,5),(13,6)),
 ((7,0),(7,1),(8,0),(9,2),(9,3),(10,3),(11,2),(12,4),(12,6),(13,4),(13,5))]
F=16383
def bits(m):
    while m:
        z=m&-m; yield z.bit_length()-1; m-=z
seps=[sum(1<<j for j in c) for k in (0,1,2) for c in I.combinations(range(14),k)]
ls=[]; ss=[]
for s in seps[15:]:
    free=F^s; l=free
    while l:
        if 2<=l.bit_count()<=10: ls.append(l); ss.append(s)
        l=(l-1)&free
L=np.array(ls,np.int32); S=np.array(ss,np.int32); R=F^L^S; del ls,ss
A=L&127; B=R>>7; Q=S&127; T=S>>7
MX=(A!=0)&(B!=0); IX=A+128*Q; IY=B+128*T
pc=np.array([i.bit_count() for i in range(128)],np.int16)
sub=np.arange(128,dtype=np.int16)
mem=((sub[:,None]>>np.arange(7))&1).astype(np.int16)
profiles=np.array([p for p in I.product(range(3),repeat=7) if sum(p)==4 and p.count(0)<=4],np.int16)
idx={tuple(r):i for i,r in enumerate(profiles)}
dem=(3-profiles)@mem.T
interfaces=[]
for es in I.combinations(range(49),4):
    if any(len({v//7 for v in m})==len({v%7 for v in m})==3 for m in I.combinations(es,3)):
        interfaces.append(es)
E=np.array(interfaces,np.int16); ex=E//7; ey=E%7; N=len(E)
pr=[]; ext=[]; active=[]
for fr,to in ((ex,ey),(ey,ex)):
    h=np.stack([(fr==j).sum(axis=1) for j in range(7)],axis=1)
    pr.append(np.array([idx[tuple(row)] for row in h],np.int16))
    active.append((h!=0).sum(axis=1))
    ext.append(np.stack([np.bitwise_or.reduce(np.where((p>>fr)&1,1<<to,0),axis=1)
                         for p in range(128)]).astype(np.uint8))
def bitset(b): return int.from_bytes(np.packbits(b,bitorder="little").tobytes(),"little")
def unpack(b):
    return np.unpackbits(np.frombuffer(b.to_bytes((N+7)//8,"little"),np.uint8),bitorder="little")[:N]
@functools.lru_cache(maxsize=1024)
def nocross(p,b): return bitset((ext[0][p]&b)==0)
def hall(d,p,q):
    f=127^p^q
    pred=np.array([(127^(1<<j))&(127^p if f>>j&1 else 127) for j in range(7)])
    cap=np.minimum(d,pc[sub[:,None]&pred]).sum(axis=1)
    return (dem<=cap).all(axis=1)

def verify(rows,H):
    def reach(u,f,removed):
        seen=todo=1<<u
        while todo:
            z=todo&-todo; todo-=z; j=z.bit_length()-1
            r=rows[j] if j!=removed[0] else rows[j]&~(1<<removed[1])
            add=r&f&~seen; seen|=add; todo|=add
        return seen
    for s in seps:
        f=F^s
        assert all(reach(u,f,(-1,-1))==f for u in bits(f))
    assert all(not(rows[u]>>u&1) and rows[u].bit_count()==3+(u>=7)
               and sum(r>>u&1 for r in rows)==4-(u>=7) for u in range(14))
    cert={}
    for u,v in H:
        for s in seps:
            if s&((1<<u)|(1<<v)): continue
            l=reach(u,F^s,(u,v))
            if not (l>>v&1): cert[u,v]=(s,l); break
    return cert

def optimize(H,J,K,num,hd,halltabs):
    es=interfaces[J]; v=IDPool(); cn=[]; new=v.id
    # Seven-vertex matrices on X and reverse(Y); both have row sum
    # 3 minus their fixed interface degree and column sums hd[side].
    vars=[{(a,b):new() for a in range(7) for b in range(7) if a!=b} for side in range(2)]
    def exact(z,n):
        if not n: cn.extend([[-j] for j in z])
        elif n==len(z): cn.extend([[j] for j in z])
        else: cn.extend(CardEnc.equals(z,bound=int(n),vpool=v,encoding=1).clauses)
    for side in range(2):
        for j in range(7):
            exact([a for (u,w),a in vars[side].items() if u==j],3-profiles[pr[side][J],j])
            exact([a for (u,w),a in vars[side].items() if w==j],hd[side][j])
    @functools.lru_cache(None)
    def absent(edges):
        z=new()
        cn.extend([[-z,-a] for a in edges])
        cn.append([z,*edges])
        return z
    @functools.lru_cache(None)
    def state(side,pq):
        p=pq&127; other=127^p^(pq>>7)
        return absent(tuple(a for (u,w),a in vars[side].items() if p>>u&1 and other>>w&1))
    def pair(i): return (state(0,int(IX[i])),state(1,int(IY[i])))
    # For connectivity do NOT use any pruning that presupposes connectivity.
    possible=((ext[0][A,J]&B)==0)
    possible &= halltabs[0][IX,pr[0][J]] & halltabs[1][IY,pr[1][J]]
    zeros={pair(i) for i in np.flatnonzero(possible & (num==0))}
    cn.extend([[-a,-b] for a,b in sorted(zeros)])
    @functools.lru_cache(None)
    def conj(a,b):
        z=new(); cn.extend([[-z,a],[-z,b],[-a,-b,z]]); return z
    hs=[[],[]]; mixed=[]
    for ei in range(11):
        choices=[set(),set()]
        for i in np.flatnonzero(possible & (num==1) & K[ei]):
            choices[int(MX[i])].add(conj(*pair(i)))
        mixed.extend(choices[1])
        for mode,cs in enumerate((choices[0],choices[0]|choices[1])):
            h=new(); hs[mode].append(h)
            cn.append([-h,*sorted(cs)])
            cn.extend([[-c,h] for c in cs])
    # Test (pure witnesses only) and (at least one mixed witness).
    out=[]
    for mode in range(2):
        with Solver(name='cadical195',bootstrap_with=cn) as sol:
            if mode: sol.add_clause(sorted(set(mixed)))
            for k in range(11,-1,-1):
                act=new()
                if k:
                    for cl in CardEnc.atleast(hs[mode],bound=k,vpool=v,encoding=1).clauses:
                        sol.add_clause([-act,*cl])
                if not sol.solve(assumptions=[act]): continue
                pos=set(sol.get_model()); rows=[0]*14
                for u,w in H: rows[u]|=1<<w
                for e in es: rows[e//7]|=1<<(7+e%7)
                for side in range(2):
                    for (a,b),z in vars[side].items():
                        if z in pos:
                            if side: rows[b+7]|=1<<(a+7)
                            else: rows[a]|=1<<b
                cert=verify(rows,H)
                assert len(cert)>=k and (not mode or len(cert)==k)
                out.append((k,rows,cert))
                break
            else: out.append((-1,None,None))
    return out

best=(-1,None)
for fi,H in enumerate(forests):
    K=[((L>>u)&(R>>w)&1).astype(bool) for u,w in H]
    num=sum(a.astype(np.uint8) for a in K)
    hd=[tuple(4-sum(w==j for u,w in H) for j in range(7)),
        tuple(4-sum(u==7+j for u,w in H) for j in range(7))]
    halltabs=[]
    for side in range(2):
        tab=np.zeros((16384,len(profiles)),bool)
        for p in range(128):
            for q in range(128):
                if p&q or q.bit_count()>2: continue
                tab[p+128*q]=hall(hd[side],p,q)
        halltabs.append(tab)
    @functools.lru_cache(None)
    def local(s,p,q):
        ok=halltabs[s][p+128*q,pr[s]]
        if p: ok &= pc[ext[s][p]]>=3-q.bit_count()
        return bitset(ok)
    cover=np.zeros(N,np.int8); pure=np.zeros(N,np.int8)
    for kk in K:
        either=0; one=0
        for i in np.flatnonzero(kk&(num==1)):
            p,q,b,t=map(int,(A[i],Q[i],B[i],T[i]))
            good=local(0,p,q)&local(1,b,t)
            if not good: continue
            if p and b: good &= nocross(p,b)
            else: one|=good
            either|=good
        cover+=unpack(either).astype(np.int8); pure+=unpack(one).astype(np.int8)
    print("forest",fi,"unconditional individual-support histogram",
          np.bincount(cover,minlength=12).tolist(),flush=True)
    for x,y in ((3,3),(3,4),(4,3),(4,4)):
        subset=np.flatnonzero((active[0]==x)&(active[1]==y))
        # One labelled interface per orbit, deliberately selected for high
        # individual support. There are NO all-eleven star assumptions here.
        j=int(subset[np.argmax(12*cover[subset].astype(np.int16)+pure[subset])])
        res=optimize(H,j,K,num,hd,halltabs)
        print(" panel",x,y,"interface",interfaces[j],"individual any/pure",int(cover[j]),int(pure[j]),
              "exact joint pure/mixed",res[0][0],res[1][0],flush=True)
        for mode,(k,rows,cert) in enumerate(res):
            if k>best[0]:
                best=k,(fi,interfaces[j],mode,rows,cert)
    local.cache_clear()
print("best verified panel attainer (interface e=7*x+y_local)",best,
      "deletion sets",len(seps),"seconds",round(time.monotonic()-start,2))
```
