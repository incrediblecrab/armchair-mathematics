```python
import base64, itertools as it, json, zlib, time
from collections import Counter
from functools import lru_cache
import numpy as np

payload = r"""c-n>4ZEnLL41nPa`3L?0!&#!-{~Cj|n<mxoCPh`EM>e)0&2_mnQE^!kqWgCLrkLMy#gACN(L`CImXnYqjHLHcY)WV;zOO+NtCsyZ3vqFi@LE!`ql{9bNfy&FJ2CyEf)k-KmgE^+|4mc(lMT^lA3kZvtt#lfNhm>Llf)Z}k_5&)`&|oGFcwMTI?6*Z?$rWXIwu7sNoWi%ybg`QWdsUVkdA`cp2J;=YGcB>&FVdWUJDW!!<K>BRO^G{LwX}whSEtCPX3{3OqkFbMw$LWkT9{|l%*&^qBfWk$*~BX7-dbFCXzZ6_GMAeHX8PI2>LoS6=_W(>g$l#lh6Ie*&?!57oP+B$^m73f25Gg@6d}>m2I(^@^WTYo3<rdp8MzT$^XN0(5Joa<G#NDZ8G2z"""
seeds=json.loads(zlib.decompress(base64.b85decode(payload)))
ids=[0,1,2,3,17,18,19,88]  # All open seed IDs from both exhaustive extension screens.
pw=3**np.arange(5,dtype=np.int32)
V=(np.arange(243)[:,None]//pw%3).astype(np.int16)
sign=lambda a: np.sign(a)
start=time.monotonic()

@lru_cache(None)
def move(d,x):
    # The linear chart fixing the old span and sending x to e_d.
    j=next(j for j in range(d,5) if V[x,j])
    B=np.eye(5,dtype=np.int16)
    B=np.vstack([*B[:d],V[x],*(B[k] for k in range(d,5) if k!=j)])
    M=np.concatenate([B,np.eye(5,dtype=np.int16)],axis=1)
    for k in range(5):
        h=k+int(np.flatnonzero(M[k:,k])[0])
        M[[k,h]]=M[[h,k]]
        M[k]=M[k]*M[k,k]%3
        f=M[:,k].copy(); f[k]=0
        M=(M-f[:,None]*M[k])%3
    tab=(V@M[:,5:]%3@pw).astype(np.uint8)
    assert tab[x]==3**d and np.array_equal(tab[:3**d],np.arange(3**d))
    return tab

def normalize(r,points):
    p=list(points)
    for i,x in enumerate(p):
        if x>=3**r:
            t=move(r,x)
            p[i:]=[int(t[z]) for z in p[i:]]
            r+=1
    return tuple(p)

@lru_cache(None)
def aut(sid):
    r,*core=seeds[sid]
    U=V[core,:r]
    U0=np.unique(U,axis=0)
    frames=U0[np.array(list(it.permutations(range(len(U0)),r+1)))]
    image=((U@(frames[:,1:]-frames[:,:1])+frames[:,:1])%3)@pw[:r]
    frames=frames[(np.sort(image,axis=1)==sorted(core)).all(1)]
    # Extend each affine map by fixing every standard outside basis point.
    mats=frames[:,1:]-frames[:,:1]
    trans=frames[:,:1]
    lo=(V[:,:r]@mats+(1-V[:,r:].sum(1))[:,None]*trans)%3@pw[:r]
    tabs=(lo+(V[:,r:]@pw[r:])).astype(np.uint8)
    assert len(tabs)>0
    return tabs

@lru_cache(None)
def perms(caps):
    return [p for p in it.permutations(range(len(caps))) if tuple(caps[i] for i in p)==caps]

def canon(sid,caps,points):
    r=seeds[sid][0]
    tab=aut(sid)
    best=1<<31
    for p in perms(caps):
        z=normalize(r,tuple(points[i] for i in p))
        codes=tab[:,z[0]].astype(np.int32)
        for x in z[1:]: codes=codes*256+tab[:,x]
        best=min(best,int(codes.min()))
    return tuple(best>>s&255 for s in reversed(range(0,8*len(caps),8)))

@lru_cache(None)
def choices(caps):
    return np.array(list(it.product(*(range(v+1) for v in caps))),dtype=np.int16)

def screen(sid,caps,e):
    r,*core=seeds[sid]
    points=core+list(e)
    frame=[0]+[1+j for j in range(r)]
    for j,x in enumerate(e):
        if x>=3**r:
            assert x==3**r
            frame.append(9+j); r+=1
    cap=np.array((2,)*9+caps,dtype=np.int16)
    free=[j for j in range(len(points)) if j not in frame]
    F=choices(tuple(map(int,cap[free])))
    v=V[np.array(points)[free],:r]
    # Homogeneous barycentric columns: (1-sum(v),v).
    piv=(-F@np.column_stack((1-v.sum(1),v)))%3
    ok=(piv<=cap[frame]).all(1)
    length=F.sum(1)+piv.sum(1)
    if np.any(ok&(length==15)): return 1
    idx=np.flatnonzero(ok&(length==3))
    if not len(idx): return 0
    bound=cap[free+frame]
    a=np.column_stack((F[idx],piv[idx]))
    if any(np.any(np.all(a+x<=bound,axis=1)) for x in a): return 2
    idx=np.flatnonzero(ok&(length==6))
    b=np.column_stack((F[idx],piv[idx]))
    return 3 if any(np.any(np.all(b+x<=bound,axis=1)) for x in a) else 0

prefixes=[(1,),(2,),(1,1),(2,1),(2,2),
          (1,1,1),(2,1,1),(2,2,1),(2,2,2),(2,1,0),(2,2,0)]
opens={}
for caps in prefixes:
    counts=Counter()
    for sid in ids:
        r=seeds[sid][0]
        old=opens[sid,caps[:-1]] if len(caps)>1 else [()]
        visited=set(); kept=[]
        for e in old:
            d=r
            for z in e:
                if z>=3**d: d+=1
            for x in range(3**d+int(d<5)):
                ee=canon(sid,caps,e+(x,))
                if ee in visited: continue
                visited.add(ee)
                dd=r
                for z in ee:
                    if z>=3**dd: dd+=1
                # A nonspanning mod-9 difference matrix factors through a spanning
                # one (Smith form); it suffices to retain full rank at twelve.
                if dd+(3-len(caps))<5: continue
                st=0 if caps[-1]==0 else screen(sid,caps,ee)
                counts[st]+=1
                if st==0: kept.append(ee)
        opens[sid,caps]=sorted(kept)
    print(caps,"[open,15,3+3,3+6]",[counts[j] for j in range(4)],
          "elapsed",round(time.monotonic()-start,1),flush=True)

# Portable compact representation: regenerate cap-zero extensions from the
# 11-column parents, rather than passing all their deleted-column choices.
keep=[(1,1,1),(2,1,1),(2,2,1),(2,2,2),(2,1),(2,2)]
data=[[sid,seeds[sid],[[list(c),opens[sid,c]] for c in keep if opens[sid,c]]] for sid in ids]
encoded=base64.b85encode(zlib.compress(json.dumps(data,separators=(",",":")).encode(),9)).decode()
print("full-rank final / zero-deletion parent payload",len(encoded),encoded)
```
