```python
import os, tempfile, time
work = tempfile.mkdtemp(prefix="k4n15-")
src = r'''
from itertools import permutations, combinations_with_replacement
from collections import Counter
import networkx as nx
import numpy as np
import random

def canon(a,b,edges):
    return min(tuple(sorted(sum(1 << p[v] for u,v in edges if u == t)
                            for t in range(a))) for p in permutations(range(b)))

def trees():
    T = {(0,1,()), (1,0,(0,))}
    for m in range(2,9):
        for G in nx.nonisomorphic_trees(m):
            if m + sum(d == 1 for _,d in G.degree()) > 10:
                continue
            colors = nx.bipartite.color(G)
            for s in (0,1):
                U = [u for u in G if colors[u] == s]
                V = [v for v in G if colors[v] != s]
                if max(len(U),len(V)) <= 4:
                    E = [(i,j) for i,u in enumerate(U) for j,v in enumerate(V) if G.has_edge(u,v)]
                    T.add((len(U),len(V),canon(len(U),len(V),E)))
    return sorted(T)

def forests(h):
    for F in combinations_with_replacement(trees(),15-h):
        if sum(a for a,b,t in F)==8 and sum(b for a,b,t in F)==7:
            yield F

def rows(F):
    H=[]; offset=0
    for a,b,t in F:
        H.extend(z << offset for z in t)
        offset += b
    return tuple(H)

def transpose(H,b):
    return tuple(sum(1<<i for i,z in enumerate(H) if z>>j&1) for j in range(b))

def mixed(R,C,rng):
    # Bipartite Havel-Hakimi, followed by margin-preserving switches.
    R=list(R); rem=list(C); nr=len(R); nc=len(C); A=[0]*nr
    order=list(range(nr)); rng.shuffle(order); order.sort(key=lambda i:-R[i])
    for i in order:
        cs=list(range(nc)); rng.shuffle(cs); cs.sort(key=lambda j:-rem[j])
        for j in cs[:R[i]]:
            if rem[j]<=0: return None
            rem[j]-=1; A[i]|=1<<j
    if any(rem): return None
    for _ in range(12*nr):
        i,j=rng.sample(range(nr),2)
        a=A[i]&~A[j]; b=A[j]&~A[i]
        if a and b:
            u=rng.choice([1<<c for c in range(nc) if a>>c&1])
            v=rng.choice([1<<c for c in range(nc) if b>>c&1])
            A[i]^=u|v; A[j]^=u|v
    return A

def residual_matching(M,r,c):
    Y=((1<<15)-1)^M[r]
    A=[z&Y for z in M if not (z>>c&1)]
    pair=[-1]*15
    def aug(i,seen):
        z=A[i]
        while z:
            b=z&-z; z-=b
            if seen[0]&b: continue
            seen[0]|=b; j=b.bit_length()-1
            if pair[j]<0 or aug(pair[j],seen):
                pair[j]=i
                return True
        return False
    return sum(aug(i,[0]) for i in range(len(A)))

def sample(F,rng,reps=8):
    H=rows(F); C=transpose(H,7); hist=Counter(); hits=[]
    E=[(i,j) for i,z in enumerate(H) for j in range(7) if z>>j&1]
    for special in range(7):
        for _ in range(reps):
            B=mixed([6-z.bit_count() for z in H],[5-(j<4) for j in range(8)],rng)
            A=mixed([5-(i<4) for i in range(7)],
                    [6+(j==special)-z.bit_count() for j,z in enumerate(C)],rng)
            if A is None or B is None: continue
            M=[h|(b<<7) for h,b in zip(H,B)]+[z|((1<<(7+i)) if i<4 else 0) for i,z in enumerate(A)]
            assert [z.bit_count() for z in M]==[6]*8+[5]*7
            assert [z.bit_count() for z in transpose(M,15)]==[6+(j==special) for j in range(7)]+[5]*8
            n=sum(residual_matching(M,r,c)<=8-(c==special) for r,c in E)
            hist[n]+=1
            if n==len(E): hits.append(M)
    return hist,hits

PC=np.array([i.bit_count() for i in range(256)],dtype=np.int16)
def takebits(z):
    while z:
        b=z&-z; z-=b
        yield b.bit_length()-1

def domains(H,ell):
    # Necessary one-rectangle signatures (high rows, high cols, low rows, low cols).
    C=transpose(H,7); hm=list(map(int.bit_count,H)); cm=list(map(int.bit_count,C))
    union=np.zeros(256,dtype=np.int16); ymin=np.full(256,8,dtype=np.int16)
    xmin=np.full(128,7,dtype=np.int16)
    for t in range(1,256):
        b=t&-t; r=b.bit_length()-1
        union[t]=union[t-b]|H[r]
        ymin[t]=min(ymin[t-b],2+hm[r])
    for t in range(1,128):
        b=t&-t; c=b.bit_length()-1
        xmin[t]=min(xmin[t-b],1+cm[c])
    ret={}
    for r,z in enumerate(H):
        for c in takebits(z):
            I=np.array([t for t in range(256) if t&C[c]==1<<r],dtype=np.int16)
            J=np.array([t for t in range(128) if t&z==1<<c],dtype=np.int16)
            g,f=np.nonzero((union[I,None]&J)==1<<c)
            i=PC[I[g]]; j=PC[J[f]]
            ux=xmin[J[f]]; uy=ymin[I[g]]
            dlr=np.maximum(0,j-2); dlc=np.maximum(0,i-3)
            opts=set()
            for x in range(8):
                y=12-i-j-x
                ok=(y>=0)&(y<=uy)&(x<=ux)&(x*dlr+y*dlc<=ell)
                # With a four-matching and only ell edges, the largest light degree is ell-3.
                ok &= ((x==0)|(dlr<=ell-3)) & ((y==0)|(dlc<=ell-3))
                sig=(i[ok]*8+j[ok])*8+x
                for v in np.unique(sig):
                    v=int(v); ii,jj=v//64,(v//8)%8
                    opts.add((ii,jj,x,12-ii-jj-x))
            ret[r,c]=opts
    return ret

def pack(H,D,rd=None,cd=None):
    D={e:set(opts) for e,opts in D.items()}
    if not all(D.values()): return False
    stars=[]
    for side,n in [(0,8),(1,7)]:
        for v in range(n):
            E=[e for e in D if e[side]==v]
            if not E: continue
            if side==0:
                stars.append((E,1,3,7,8-(rd[v] if rd else 6)+len(E)))
            else:
                stars.append((E,0,2,8,7-(cd[v] if cd else 6)+len(E)))
    while True:
        changed=False
        for E,a,b,p,q in stars:
            pairs=[{(s[a],s[b]) for s in D[e]} for e in E]
            for t,e in enumerate(E):
                poss={(0,0)}
                for w,P in enumerate(pairs):
                    if w!=t:
                        poss={(x+i,y+j) for x,y in poss for i,j in P if x+i<=p and y+j<=q}
                keep={(i,j) for i,j in pairs[t] if any(x+i<=p and y+j<=q for x,y in poss)}
                new={s for s in D[e] if (s[a],s[b]) in keep}
                if not new: return False
                if len(new)!=len(D[e]):
                    D[e]=new; changed=True
        if not changed: return D
'''
path=os.path.join(work,"sieve.py")
with open(path,"x") as f: f.write(src)
exec(compile(src,path,"exec"))
print("WORK",work,flush=True)
rng=random.Random(41512)
F12=list(forests(12)); F13=list(forests(13))
initial=[F for F in F12 if sorted((a,b) for a,b,t in F)==[(2,3),(3,2),(3,2)]]
total=Counter()
for F in initial:
    hist,hits=sample(F,rng)
    total.update(hist)
    print("three-tree",rows(F),"completed-matrix histogram",sorted(hist.items()),"all-pass",hits,flush=True)
print("combined",sorted(total.items()),flush=True)
for ell,h,Fs in [(4,12,F12),(4,13,F13),(5,13,F13)]:
    counts=Counter(); survivors=[]; start=time.monotonic()
    for F in Fs:
        H=rows(F); D=domains(H,ell)
        key="empty local domain" if not all(D.values()) else "size packing" if not pack(H,D) else "survives"
        counts[key]+=1
        if F in initial: counts["three-tree: "+key]+=1
        if key=="survives": survivors.append(H)
    print("profile",(7,8,ell,h),"packed types",len(Fs),"sieve",dict(counts),
          "first survivors",survivors[:5],"seconds",round(time.monotonic()-start,2),flush=True)
```
