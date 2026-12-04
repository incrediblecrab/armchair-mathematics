```python
import os, tempfile, shutil, importlib.util
root = tempfile.mkdtemp(prefix="faceflip_")
module = r'''
from collections import Counter, defaultdict
from itertools import product
import numpy as np
import networkx as nx

def edge(u,v):
    return (u,v) if u<v else (v,u)

def make_H():
    faces=[]
    for s in range(2):
        a,b,c,d=[(s+j)%4 for j in range(4)]
        t=4+32*s
        p,q,r,x,y,z=range(t,t+6)  # B1,B2,B3,C1,C2,C3
        P=list(range(t+6,t+16))    # B1 to B2
        Q=list(range(t+16,t+26))   # C2 to C3
        T=list(range(t+26,t+32))   # A0 to B3
        faces.extend([
            [c,p]+P+[q], [x,p]+P+[q],
            [x,y]+Q+[z], [r,y]+Q+[z],
            [a,b,c,p,x,z,r]+T[::-1],
            [a,d,c,q,x,y,r]+T[::-1]])
    return tuple(tuple(f) for f in faces)

F=make_H()
def edges(faces):
    return sorted({edge(u,v) for f in faces for u,v in zip(f,f[1:]+f[:1])})
E=edges(F)
def norm(f):
    m=f.index(min(f))
    return min(tuple(f[(m+i)%len(f)] for i in range(len(f))),
               tuple(f[(m-i)%len(f)] for i in range(len(f))))
def plane_autos(faces):
    sides=defaultdict(list)
    for i,f in enumerate(faces):
        for x,y in zip(f,f[1:]+f[:1]):
            sides[edge(x,y)].append(i)
    assert all(len(v)==2 for v in sides.values())
    def match(i,j,k,h):
        m={}; inv={}; fm={}; fi={}
        stack=[(i,j,k,h)]
        while stack:
            i,j,k,h=stack.pop()
            f,g=faces[i],faces[j]
            if len(f)!=len(g): return
            L=len(f)
            if i in fm:
                if fm[i]!=j or any(m[u]!=g[(k+h*l)%L] for l,u in enumerate(f)): return
                continue
            if j in fi: return
            fm[i]=j; fi[j]=i
            for l,u in enumerate(f):
                v=g[(k+h*l)%L]
                if (u in m and m[u]!=v) or (v in inv and inv[v]!=u): return
                m[u]=v; inv[v]=u
            for u,v in zip(f,f[1:]+f[:1]):
                I=sum(sides[edge(u,v)])-i
                J=sum(sides[edge(m[u],m[v])])-j
                ff,gg=faces[I],faces[J]
                if len(ff)!=len(gg): return
                t=ff.index(u); w=gg.index(m[u]); N=len(ff)
                sg=1 if ff[(t+1)%N]==v else -1
                sh=1 if gg[(w+1)%N]==m[v] else -1
                h2=sg*sh
                stack.append((I,J,(w-t*h2)%N,h2))
        return m
    out=[]
    for j,g in enumerate(faces):
        for k,h in product(range(len(g)),(1,-1)):
            m=match(0,j,k,h)
            if m is not None: out.append(m)
    return out

def seed_orbits():
    lookup={norm(f):i for i,f in enumerate(F)}
    actions=[]
    for perm in plane_autos(F):
        A=[]
        for f in F:
            g=tuple(perm[v] for v in f)
            i=lookup[norm(g)]; r=F[i].index(g[0])
            h=1 if F[i][(r+1)%13]==g[1] else -1
            A.append((i,r,h))
        actions.append(A)
    seen=set(); result=[]
    for a,b,t,h in product(range(12),range(12),range(13),(-1,1)):
        if (a,b,t,h) in seen: continue
        orb=set()
        for P,Q in product(actions, repeat=2):
            i,r,d=P[a]; j,s,e=Q[b]
            hh=e*h*d; tt=(s+e*t-hh*r)%13
            orb.update(((i,j,tt,hh),(j,i,(-hh*tt)%13,hh)))
        assert not orb.intersection(seen)
        seen.update(orb); result.append(((a,b,t,h),len(orb)))
    assert len(seen)==3744
    return actions,result

def double(seed):
    a,b,t,h=seed
    # Rim index l of the first copy is identified with t+h*l of the second.
    M={F[b][(t+h*l)%13]:v for l,v in enumerate(F[a])}
    M.update({v:68+i for i,v in enumerate(sorted(set(range(68))-set(M)))})
    return tuple(f for i,f in enumerate(F) if i!=a)+tuple(
        tuple(M[v] for v in f) for i,f in enumerate(F) if i!=b)

def elim_order(n,E):
    adj={i:set() for i in range(n)}
    for u,v in E:
        adj[u].add(v); adj[v].add(u)
    order=[]
    while adj:
        u=min(adj,key=lambda v:len(adj[v]))
        S=adj.pop(u); order.append(u)
        for v in S:
            adj[v].discard(u); adj[v].update(S-{v})
    return order

def alpha(n,E):
    order=elim_order(n,E); r={v:i for i,v in enumerate(order)}
    B=[[] for _ in order]
    bad=np.array([[0,0],[0,-n-1]],dtype=np.int16)
    for u,v in E:
        i,j=sorted((r[u],r[v])); B[i].append(((i,j),bad))
    offset=0
    for i,ls in enumerate(B):
        S=sorted({i}|{v for scope,_ in ls for v in scope})
        arr=np.array([0,1],dtype=np.int16).reshape((2,)+(1,)*(len(S)-1))
        for scope,f in ls:
            arr=arr+f.reshape(tuple(2 if v in scope else 1 for v in S))
        m=arr.max(axis=0)
        if len(S)>1: B[S[1]].append((tuple(S[1:]),m))
        else: offset+=int(m)
    return offset

def oddg(n,E):
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import shortest_path
    L=[(u+p*n,v+(1-p)*n) for u,v in E for p in (0,1)]
    x,y=zip(*L)
    C=csr_matrix((np.ones(len(L)),(x,y)),shape=(2*n,2*n))
    D=shortest_path(C,directed=False,unweighted=True,indices=np.arange(n))
    return int(D[np.arange(n),n+np.arange(n)].min())
'''
with open(os.path.join(root,"research.py"),"w") as f: f.write(module)
import sys, time, pickle
sys.path.insert(0,root)
from research import *
print("workspace",root,flush=True)
print("accelerators",{x:shutil.which(x) for x in ("g++","clang++","labelg","nauty-labelg")},
      {x:importlib.util.find_spec(x) is not None for x in ("igraph","pynauty","numba")},flush=True)
assert len(E)==78 and len(F)==12 and all(len(f)==len(set(f))==13 for f in F)
print("H order, size, alpha, odd girth",68,len(E),alpha(68,E),oddg(68,E),flush=True)
start=time.monotonic()
actions,orbits=seed_orbits()
print("plane automorphisms, seed orbits",len(actions),len(orbits),flush=True)
hist=Counter(); weighted=Counter(); seeds=[]
for seed,mult in orbits:
    fs=double(seed); es=edges(fs)
    assert len(es)==143 and len(fs)==22 and oddg(123,es)==13
    val=alpha(123,es)
    hist[val]+=1; weighted[val]+=mult
    if val==56: seeds.append(seed)
with open(os.path.join(root,"seeds.pkl"),"wb") as file: pickle.dump(seeds,file)
print("alpha by plane orbit",sorted(hist.items()),"by ordered gluing",sorted(weighted.items()))
print("first alpha=56 seed",seeds[:1],"seconds",round(time.monotonic()-start,2))
```
