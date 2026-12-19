```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes, subprocess
import numpy as np
from pysat.solvers import Solver

start = monotonic()
H = []
n = 4
for w in (0, 1):
    x = w + 2
    a,b,y,c,d,z = range(n,n+6); n += 6
    A = [a,*range(n,n+10),b]; n += 10
    B = [c,*range(n,n+10),d]; n += 10
    Z = [z,*range(n,n+6),w]; n += 6
    H += [[x]+A,[y]+A,[y]+B,[z]+B,
          [x,a,y,c]+Z+[(w+1)%4],[x,b,y,d]+Z+[(w-1)%4]]
def incid(F):
    E = defaultdict(list)
    for f,C in enumerate(F):
        for i,u in enumerate(C):
            v = C[(i+1)%13]
            E[min(u,v),max(u,v)].append((f,i,u<v))
    assert all(len(q)==2 for q in E.values())
    return E

# Exact independence pricing on the seam selects the stated 286 starting doubles.
N = [0]*68
for u,v in incid(H):
    N[u] |= 1<<v; N[v] |= 1<<u
@lru_cache(None)
def alpha(S):
    if not S: return 0
    T = S; h = -1
    while T:
        b = T & -T; T -= b; q = S & N[b.bit_length()-1]; d = q.bit_count()
        if d<2: return 1+alpha(S^q^b)
        if d>h: h=d; a=b; A=q
    return max(alpha(S^a),1+alpha(S^a^A))
ms = [m for m in range(8192) if not m & ((m<<1)|(m>>12))]
wt = [m.bit_count() for m in ms]
index = {v:i for i,v in enumerate(ms)}
tab = []
for C in H:
    row = []; inner = (1<<68)-1-sum(1<<v for v in C)
    for m in ms:
        S = inner
        for i,u in enumerate(C):
            if m>>i&1: S &= ~N[u]
        row.append(alpha(S))
    tab.append(row)
pm = {(s,t):[index[sum(1<<((s+t*i)%13) for i in range(13) if m>>i&1)] for m in ms]
      for s,t in product(range(13),(-1,1))}
identity = [(i,1) for i in range(12)]
reflection = list(zip((6,7,8,9,11,10,0,1,2,3,5,4),(-1,-1,-1,-1,1,1)*2))
seen = set(); seeds = defaultdict(list)
for f,g,s,t in product(range(12),range(12),range(13),(-1,1)):
    D = f,g,s,t
    if D in seen: continue
    orbit = set()
    for P,Q in product((identity,reflection),repeat=2):
        a,e = P[f]; b,h = Q[g]; u = e*s%13; v = e*t*h
        orbit.update(((a,b,u,v),(b,a,-u*v%13,v)))
    assert not orbit&seen and D==min(orbit)
    seen.update(orbit)
    A = max(tab[f][j]+tab[g][i]+wt[i] for i,j in enumerate(pm[s,t]))
    seeds[A].append(D)
assert len(seeds[56])==286 and len(seen)==3744
def double(f,g,s,t):
    D = {u:H[f][(s+t*i)%13] for i,u in enumerate(H[g])}
    D.update((u,68+i) for i,u in enumerate(sorted(set(range(68))-D.keys())))
    return [c[:] for i,c in enumerate(H) if i!=f]+[[D[v] for v in c] for i,c in enumerate(H) if i!=g]

# Injective encoding of rooted spherical maps: walk the faces in discovery
# order and name vertices in first-occurrence order. Minimize over starts
# with the largest facial degree word, in both orientations. Equality of
# strings supplies an actual vertex bijection, not just a hash match.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
extern "C" void canon(const unsigned char *p, unsigned char *out){
    constexpr int M=22, K=13, L=M*K;
    int first[128*128],mate[L],deg[128]={};
    memset(first,-1,sizeof(first));
    for(int f=0;f<M;f++) for(int i=0;i<K;i++){
        int k=K*f+i,u=p[k],v=p[K*f+(i+1)%K],id=128*std::min(u,v)+std::max(u,v);
        if(first[id]<0){first[id]=k;deg[u]++;deg[v]++;}
        else {mate[first[id]]=k;mate[k]=first[id];}
    }
    uint64_t best=0;
    int starts[2*L],ns=0;
    for(int f=0;f<M;f++)for(int rev=0;rev<2;rev++){
        int t=rev?12:1;
        uint64_t word=0,mask=(uint64_t(1)<<52)-1;
        for(int j=0;j<K;j++){int d=deg[p[K*f+(j*t)%K]]; assert(d<16);word=word*16+d;}
        for(int j=0;j<K;j++){
            if(word>best){best=word;ns=0;}
            if(word==best)starts[ns++]=2*(K*f+(j*t)%K)+rev;
            word=((word<<4)&mask)|(word>>48);
        }
    }
    for(int st=0;st<ns;st++){
        int k=starts[st]/2, Q[M]={k/K},i0[M]={k%K},sg[M]={starts[st]%2?12:1},nq=1,nv=0;
        bool visited[M]={}; visited[k/K]=true;
        unsigned char names[128]={},buf[L];
        for(int h=0;h<nq;h++){
            int f=Q[h],i=i0[h],t=sg[h];
            for(int j=0;j<K;j++){
                int ii=(i+t)%K,u=p[K*f+i],v=p[K*f+ii];
                if(!names[u])names[u]=++nv;
                buf[K*h+j]=names[u];
                int m=mate[K*f+(t==1?i:ii)],g=m/K,r=m%K;
                if(!visited[g]){
                    visited[g]=true;Q[nq]=g;
                    if(p[m]==v){i0[nq]=r;sg[nq]=1;}
                    else {i0[nq]=(r+1)%K;sg[nq]=12;}
                    nq++;
                }
                i=ii;
            }
        }
        assert(nq==M && nv==123);
        if(!st || memcmp(buf,out,L)<0)memcpy(out,buf,L);
    }
}
'''
tmp = TemporaryDirectory()
cp = Path(tmp.name)/"map.cpp"; cp.write_text(cpp)
lib = cp.with_suffix(".so")
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(cp),"-o",str(lib)],check=True)
canon = ctypes.CDLL(str(lib)).canon
canon.argtypes = [ctypes.c_void_p,ctypes.c_void_p]; canon.restype = None
out = ctypes.create_string_buffer(286)
def key(F):
    a = np.asarray(F,dtype=np.uint8,order="C")
    canon(a.ctypes.data,out)
    return out.raw

def lift(E):
    adj = [[] for _ in range(246)]
    for u,v in E:
        for i in (0,1):
            a=2*u+i; b=2*v+1-i
            adj[a].append(b); adj[b].append(a)
    return adj
def flips(F):
    E=incid(F); shared=defaultdict(list)
    for edge,((f,_,_),(g,_,_)) in E.items(): shared[min(f,g),max(f,g)].append(edge)
    adj=lift(E)
    # Full parity-double-cover check for the parent, including nonfacial walks.
    for u in range(123):
        S={2*u}; frontier=S
        for _ in range(12):
            frontier={w for v in frontier for w in adj[v]}-S
            S=S|frontier
        assert 2*u+1 not in S
    for (f,g),sh in sorted(shared.items()):
        ls=len(sh); h=13-ls
        if h<=1: continue
        pathadj=defaultdict(list)
        for u,v in sh:pathadj[u].append(v);pathadj[v].append(u)
        ends=sorted(v for v in pathadj if len(pathadj[v])==1)
        if len(ends)!=2 or max(map(len,pathadj.values()))>2:continue
        a,b=ends; path=[a]; prev=-1
        while path[-1]!=b:
            u=path[-1]; v=next(x for x in pathadj[u] if x!=prev)
            path.append(v);prev=u
        if len(path)!=ls+1:continue
        sh=set(sh); rim=defaultdict(list)
        for C in (F[f],F[g]):
            for u,v in zip(C,C[1:]+C[:1]):
                if (min(u,v),max(u,v)) not in sh:rim[u].append(v);rim[v].append(u)
        if len(rim)!=2*h or any(len(n)!=2 for n in rim.values()) or a not in rim:continue
        R=[a,min(rim[a])]
        while R[-1]!=a:
            x,y=rim[R[-1]]; R.append(y if x==R[-2] else x)
        R.pop()
        if len(R)!=2*h or R[h]!=b:continue
        B=[C for i,C in enumerate(F) if i not in (f,g)]
        for u,v in sh:
            for i in (0,1):
                x=2*u+i;y=2*v+1-i;adj[x].remove(y);adj[y].remove(x)
        for j in range(1,h):
            u,v=R[j],R[j+h]
            if ls==1 and 2*v+1 in adj[2*u]:continue
            # Any new short odd cycle uses the whole new private path.
            S={2*u}; frontier=S; dest=2*v+1-ls%2
            for _ in range(12-ls):
                frontier={w for x in frontier for w in adj[x]}-S
                S=S|frontier
                if dest in S:break
            if dest in S:continue
            T=R[j:]+R[:j]
            yield (f,g,ls,j),B+[T[:h+1]+path[1:-1],T[h:]+[T[0]]+path[-2:0:-1]]
        for u,v in sh:
            for i in (0,1):
                x=2*u+i;y=2*v+1-i;adj[x].append(y);adj[y].append(x)

# A graph's face roots are all settled if each five-edge arc can be
# traversed without the unique exceptional step of a verified C11 map.
m=22
def X(f,i):return 1+m+13*f+i
base=[[1]]
for f in range(m):
    xs=[X(f,i) for i in range(13)]
    base.append(xs);base.extend([-u,-v] for u,v in combinations(xs,2))
patterns=[[k for k in range(16) if k.bit_count()%2!=p] for p in (0,1)]
signed=[[1-2*(k>>i&1) for i in range(4)] for k in range(16)]
arcs=[sum(1<<j for j in range(13) if (t-j)%13<5) for t in range(13)]
def screen(F):
    E=incid(F); cnf=base[:]
    for (f,i,d),(g,j,e) in E.values():
        u,v,w,x=1+f,X(f,i),1+g,X(g,j)
        for k in patterns[d!=e]:
            a,b,c,h=signed[k];cnf.append([a*u,b*v,c*w,h*x])
    # Each edge also names a face incidence for verification by integration.
    adj=[[] for _ in range(123)]
    for (u,v),((f,i,d),_) in E.items():
        sd=1 if d else -1
        adj[u].append((v,f,i,sd));adj[v].append((u,f,i,-sd))
    Q=[0];known={0};tree=[]
    for u in Q:
        for v,f,i,sd in adj[u]:
            if v not in known:
                known.add(v);Q.append(v);tree.append((u,v,f,i,sd))
    assert len(Q)==123
    left=[8191]*22;bad=[];maps=0
    with Solver(name='g4',bootstrap_with=cnf) as S:
        for f in range(22):
            while left[f]:
                b=left[f]&-left[f];i=b.bit_length()-1
                if not S.solve(assumptions=[-X(f,(i+j)%13) for j in range(5)]):
                    left[f]^=b;bad.append((f,i));continue
                M=S.get_model();maps+=1
                exc=[next(j for j in range(13) if M[X(g,j)-1]>0) for g in range(22)]
                signs=[1 if M[g]>0 else -1 for g in range(22)]
                val=[0]*123
                for u,v,g,j,sd in tree:
                    val[v]=(val[u]+sd*signs[g]*(1-2*(j==exc[g])))%11
                assert all((val[u]-val[v])%11 in (1,10) for u,v in E)
                for g,C in enumerate(F):
                    old=left[g];left[g]&=arcs[exc[g]]
                    removed=old^left[g]
                    while removed:
                        b=removed&-removed;removed-=b;j=b.bit_length()-1
                        assert (val[C[j]]-val[C[(j+5)%13]])%11 in (5,6)
    return bad,maps

keys=set(); raw=Counter(); fresh=Counter(); holes=Counter(); mapcount=0
examples=[]; worst=None; completed=Counter(); stopped=False
for A in sorted(seeds):
    for D in seeds[A]:
        for op,P in flips(double(*D)):
            raw[A,op[2]]+=1
            K=key(P)
            if K in keys:continue
            keys.add(K);fresh[A,op[2]]+=1
            bad,nm=screen(P);mapcount+=nm;holes[len(bad)]+=1
            if bad:
                if len(examples)<8:examples.append((D,op,len(bad),bad[:6]))
                if worst is None or len(bad)>worst[0]:worst=(len(bad),D,op,bad[:20])
        completed[A]+=1
        if completed[A]%50==0:
            print("progress",A,completed[A],len(keys),"unresolved maps/graphs",
                  sum(v for k,v in holes.items() if k), "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>267:
            stopped=True;break
    if stopped:break
print("completed seed orbits",sorted(completed.items()),"of",[(a,len(s)) for a,s in seeds.items()])
print("labeled legal operations on representatives",sorted(raw.items()))
print("new exact embedded keys by discovery group",sorted(fresh.items()))
print("histogram (#unsettled roots, #maps-of-graph up to embedded isomorphism)",sorted(holes.items()))
print("verified C11 witnesses",mapcount,"examples unresolved",examples,"worst",worst)
print("seconds",round(monotonic()-start,2))
tmp.cleanup()
```
