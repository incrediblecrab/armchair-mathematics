```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes, subprocess
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
H = []
n = 4
for w in (0, 1):
    x = w+2
    a,b,y,c,d,z = range(n,n+6); n += 6
    A = [a,*range(n,n+10),b]; n += 10
    B = [c,*range(n,n+10),d]; n += 10
    Z = [z,*range(n,n+6),w]; n += 6
    H += [[x]+A,[y]+A,[y]+B,[z]+B,
          [x,a,y,c]+Z+[(w+1)%4],[x,b,y,d]+Z+[(w-1)%4]]

def incid(F):
    E = defaultdict(list)
    for f,C in enumerate(F):
        assert len(set(C)) == len(C) == 13
        for i,u in enumerate(C):
            v = C[(i+1)%13]
            E[min(u,v),max(u,v)].append((f,i,u<v))
    assert all(len(q)==2 for q in E.values())
    return E

N = [0]*68
for u,v in incid(H):
    N[u] |= 1<<v; N[v] |= 1<<u
@lru_cache(None)
def alpha(S):
    if not S:return 0
    T = S; h = -1
    while T:
        b = T & -T; T -= b; q = S & N[b.bit_length()-1]; d = q.bit_count()
        if d<2:return 1+alpha(S^q^b)
        if d>h:h=d;a=b;A=q
    return max(alpha(S^a),1+alpha(S^a^A))

ms = [m for m in range(8192) if not m&((m<<1)|(m>>12))]
wt = [m.bit_count() for m in ms]; ix = {m:i for i,m in enumerate(ms)}
tab = []
for C in H:
    row = []; inner = (1<<68)-1-sum(1<<v for v in C)
    for m in ms:
        S = inner
        for i,u in enumerate(C):
            if m>>i&1:S &= ~N[u]
        row.append(alpha(S))
    tab.append(row)
pm = {(s,t):[ix[sum(1<<((s+t*i)%13) for i in range(13) if m>>i&1)] for m in ms]
      for s,t in product(range(13),(-1,1))}
identity = [(i,1) for i in range(12)]
reflection = list(zip((6,7,8,9,11,10,0,1,2,3,5,4),(-1,-1,-1,-1,1,1)*2))
seen = set(); seeds = defaultdict(list)
for D in product(range(12),range(12),range(13),(-1,1)):
    if D in seen:continue
    f,g,s,t = D; orb = set()
    for P,Q in product((identity,reflection),repeat=2):
        a,e=P[f]; b,h=Q[g]; u=e*s%13; v=e*t*h
        orb.update(((a,b,u,v),(b,a,-u*v%13,v)))
    assert not orb&seen and D==min(orb)
    seen.update(orb)
    A = max(tab[f][j]+tab[g][i]+wt[i] for i,j in enumerate(pm[s,t]))
    seeds[A].append(D)
assert len(seen)==3744

def double(f,g,s,t):
    D = {u:H[f][(s+t*i)%13] for i,u in enumerate(H[g])}
    D.update((u,68+i) for i,u in enumerate(sorted(set(range(68))-D.keys())))
    return [c[:] for i,c in enumerate(H) if i!=f]+[[D[u] for u in c] for i,c in enumerate(H) if i!=g]

cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
extern "C" void canon(const unsigned char *p, unsigned char *out){
    constexpr int M=22,K=13,L=M*K;
    int first[128*128],mate[L],deg[128]={};
    memset(first,-1,sizeof(first));
    for(int f=0;f<M;f++)for(int i=0;i<K;i++){
        int k=K*f+i,u=p[k],v=p[K*f+(i+1)%K],id=128*std::min(u,v)+std::max(u,v);
        if(first[id]<0){first[id]=k;deg[u]++;deg[v]++;}
        else{mate[first[id]]=k;mate[k]=first[id];}
    }
    uint64_t best=0;
    int starts[2*L],ns=0;
    for(int f=0;f<M;f++)for(int rev=0;rev<2;rev++){
        int t=rev?12:1;
        uint64_t word=0,mask=(uint64_t(1)<<52)-1;
        for(int j=0;j<K;j++){int d=deg[p[K*f+(j*t)%K]];assert(d<16);word=word*16+d;}
        for(int j=0;j<K;j++){
            if(word>best){best=word;ns=0;}
            if(word==best)starts[ns++]=2*(K*f+(j*t)%K)+rev;
            word=((word<<4)&mask)|(word>>48);
        }
    }
    for(int st=0;st<ns;st++){
        int k=starts[st]/2,Q[M]={k/K},i0[M]={k%K},sg[M]={starts[st]%2?12:1},nq=1,nv=0;
        bool visited[M]={};visited[k/K]=true;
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
                    else{i0[nq]=(r+1)%K;sg[nq]=12;}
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
so = cp.with_suffix(".so")
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(cp),"-o",str(so)],check=True)
lib = ctypes.CDLL(str(so)); lib.canon.argtypes=[ctypes.c_char_p,ctypes.c_void_p]; lib.canon.restype=None
out = ctypes.create_string_buffer(286)
def key(F):
    lib.canon(b"".join(map(bytes,F)),out)
    return out.raw

def close(adj,u,v,limit):
    S={u};Q=S
    for _ in range(limit):
        Q={w for x in Q for w in adj[x]}-S
        if v in Q:return True
        S=S|Q
    return False

def flips(F):
    E=incid(F); shared=defaultdict(list); adj=[[] for _ in range(246)]
    for (u,v),((f,_,_),(g,_,_)) in E.items():
        shared[min(f,g),max(f,g)].append((u,v))
        for i in (0,1):
            a=2*u+i;b=2*v+1-i
            adj[a].append(b);adj[b].append(a)
    assert all(not close(adj,2*u,2*u+1,12) for u in range(123))
    for (f,g),sh in sorted(shared.items()):
        ls=len(sh);h=13-ls
        if h<=1:continue
        pe=defaultdict(list)
        for u,v in sh:pe[u].append(v);pe[v].append(u)
        ends=sorted(v for v in pe if len(pe[v])==1)
        if len(ends)!=2 or max(map(len,pe.values()))>2:continue
        a,b=ends; path=[a];prev=-1
        while path[-1]!=b:
            u=path[-1];v=next(x for x in pe[u] if x!=prev)
            path.append(v);prev=u
        if len(path)!=ls+1:continue
        assert all(len(adj[2*u])==2 for u in path[1:-1])
        sh=set(sh);rim=defaultdict(list)
        for C in (F[f],F[g]):
            for u,v in zip(C,C[1:]+C[:1]):
                if (min(u,v),max(u,v)) not in sh:rim[u].append(v);rim[v].append(u)
        if len(rim)!=2*h or any(len(r)!=2 for r in rim.values()) or a not in rim:continue
        R=[a,min(rim[a])]
        while R[-1]!=a:
            x,y=rim[R[-1]];R.append(y if x==R[-2] else x)
        R.pop()
        if len(R)!=2*h or R[h]!=b:continue
        B=[C for i,C in enumerate(F) if i not in (f,g)]
        for u,v in sh:
            for i in (0,1):
                x=2*u+i;y=2*v+1-i;adj[x].remove(y);adj[y].remove(x)
        for j in range(1,h):
            u,v=R[j],R[j+h]
            if ls==1 and 2*v+1 in adj[2*u]:continue
            if close(adj,2*u,2*v+1-ls%2,12-ls):continue
            T=R[j:]+R[:j]
            yield (f,g,ls,j),B+[T[:h+1]+path[1:-1],T[h:]+[T[0]]+path[-2:0:-1]]
        for u,v in sh:
            for i in (0,1):
                x=2*u+i;y=2*v+1-i;adj[x].append(y);adj[y].append(x)

def X(f,i):return 23+13*f+i
base=[[1]]
for f in range(22):
    xs=[X(f,i) for i in range(13)]
    base.append(xs);base.extend([-a,-b] for a,b in combinations(xs,2))
patterns=[[tuple(1-2*(k>>i&1) for i in range(4)) for k in range(16) if k.bit_count()%2!=p]
          for p in (0,1)]
arcs=[sum(1<<j for j in range(13) if (t-j)%13<5) for t in range(13)]
def screen(F,example=False):
    E=incid(F);cnf=base[:];adj=[[] for _ in range(123)]
    for (u,v),((f,i,d),(g,j,e)) in E.items():
        a,b,c,h=1+f,X(f,i),1+g,X(g,j)
        cnf.extend([x*a,y*b,z*c,w*h] for x,y,z,w in patterns[d!=e])
        sign=1 if d else -1
        adj[u].append((v,f,i,sign));adj[v].append((u,f,i,-sign))
    Q=[0];known={0};tree=[]
    for u in Q:
        for v,f,i,sign in adj[u]:
            if v not in known:
                known.add(v);Q.append(v);tree.append((u,v,f,i,sign))
    assert len(Q)==123
    left=[8191]*22;bad=[];maps=0
    with Solver(name='g4',bootstrap_with=cnf) as S:
        for f in range(22):
            while left[f]:
                b=left[f]&-left[f];i=b.bit_length()-1
                if not S.solve(assumptions=[-X(f,(i+j)%13) for j in range(5)]):
                    left[f]^=b;bad.append((f,i));continue
                M=S.get_model();maps+=1
                exc=[next(j for j,v in enumerate(M[22+13*g:35+13*g]) if v>0) for g in range(22)]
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
                if example:return val
    return bad,maps

# Give one portable vertex-label certificate and verify its assembled coloring directly.
P=next(P for op,P in flips(double(0,0,2,1)) if op==(0,3,1,2))
val=screen(P,True);u,v=P[0][0],P[0][5];E=incid(P)
palette=[{(x+2*j)%11 for j in range(5)} for x in val]
edges4=list(combinations(range(4),2)); kg=[{0,i+1} for i in range(4)]
for c,(a,b) in enumerate(edges4,5):kg[a].add(c);kg[b].add(c)
T=nx.Graph(); colors={a:kg[a] for a in range(4)}
for a,b in edges4:
    img={x:(a,b,x) for x in range(123)};img[u]=a;img[v]=b
    sigma={}
    for mask in range(4):
        old=[c for c in range(11) if (int(c in palette[u])+2*int(c in palette[v]))==mask]
        new=[c for c in range(11) if (int(c in kg[a])+2*int(c in kg[b]))==mask]
        assert len(old)==len(new);sigma.update(zip(old,new))
    for x in range(123):
        m={sigma[c] for c in palette[x]}
        assert colors.setdefault(img[x],m)==m
    T.add_edges_from((img[x],img[y]) for x,y in E)
assert all(len(colors[x])==5 for x in T) and all(not colors[x]&colors[y] for x,y in T.edges)
D=nx.Graph()
for x,y in T.edges:
    D.add_edges_from([((x,0),(y,1)),((x,1),(y,0))])
og=min(nx.shortest_path_length(D,(x,0),(x,1)) for x in T)
print("example label string by vertex ID 0..122, A=10:",
      ''.join("0123456789A"[x] for x in val),flush=True)
print("terminals",u,v,"labels",val[u],val[v],"overlap",sorted(palette[u]&palette[v]),
      "assembly",len(T),T.number_of_edges(),nx.number_of_selfloops(T),nx.check_planarity(T)[0],og,flush=True)

keys=set();raw=Counter();fresh=Counter();hist=Counter();verified=0;unresolved=[]
for A,ds in sorted(seeds.items()):
    parents={}
    for d in ds:
        k=key(double(*d))
        if k not in parents:parents[k]=[d,0]
        parents[k][1]+=1
    for d,mult in parents.values():
        for op,P in flips(double(*d)):
            raw[A,op[2]]+=mult
            k=key(P)
            if k in keys:continue
            keys.add(k);fresh[A,op[2]]+=1
            if A<=57:continue
            bad,nm=screen(P);verified+=nm;hist[len(bad)]+=1
            if bad:unresolved.append((d,op,bad))
    if A in (56,57):assert len(keys)=={56:52651,57:118360}[A]
    print("finished",A,"parents",len(parents),"cumulative embedded keys",len(keys),
          "seconds",round(monotonic()-start,1),flush=True)
print("raw operations",sorted(raw.items()),"total",sum(raw.values()))
print("fresh keys",sorted(fresh.items()),"total",len(keys),"root incidences",286*len(keys))
print("alpha 58,59 unresolved-root histogram",sorted(hist.items()),"maps verified",verified)
print("unresolved examples",unresolved[:5])
tmp.cleanup()
```
