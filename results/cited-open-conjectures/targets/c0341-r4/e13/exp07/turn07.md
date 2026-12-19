```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes, subprocess
from pysat.solvers import Solver

start = monotonic()

# Exact upper bound for U, independent of any graph search. When both ends
# of the five-edge path are selected, at least one indicated edge is empty.
masks = [m for m in range(64) if not m & (m << 1)]
assert all(int((m & 33) == 33) <= int((m & 6) == 0) + int((m & 24) == 0)
           for m in masks)
print("five-edge path certificate:", len(masks), "independent masks checked;",
      "each empty-edge probability is 1-2(5/11)=1/11", flush=True)

H = []
n = 4
for w in (0,1):
    x=w+2
    a,b,y,c,d,z=range(n,n+6); n+=6
    A=[a,*range(n,n+10),b]; n+=10
    B=[c,*range(n,n+10),d]; n+=10
    Z=[z,*range(n,n+6),w]; n+=6
    H += [[x]+A,[y]+A,[y]+B,[z]+B,
          [x,a,y,c]+Z+[(w+1)%4],[x,b,y,d]+Z+[(w-1)%4]]
def incid(F):
    E=defaultdict(list)
    for f,C in enumerate(F):
        assert len(C)==len(set(C))==13
        for i,u in enumerate(C):
            v=C[(i+1)%13]
            E[min(u,v),max(u,v)].append((f,i,u<v))
    assert all(len(q)==2 for q in E.values())
    return E
def double(f,g,s,t):
    D={u:H[f][(s+t*i)%13] for i,u in enumerate(H[g])}
    D.update((u,68+i) for i,u in enumerate(sorted(set(range(68))-D.keys())))
    return [c[:] for i,c in enumerate(H) if i!=f]+[[D[u] for u in C] for i,C in enumerate(H) if i!=g]

# Verify the example from vertex IDs and an edge deletion/insertion alone.
example=set(incid(double(0,0,2,1)))
example.remove((4,6))
assert (1,19) not in example
example.add((1,19))
s="010AA123349876543212456789A01256789A00A998A987654321876543210A7654320AA988776543210A9654321001223123456789A10A9876543456789"
lab=[int(c,11) for c in s]
assert len(lab)==123 and all((lab[u]-lab[v])%11 in (1,10) for u,v in example)
print("example verified: delete 4--6, insert 1--19, terminals 6 and 23;",
      "labels",lab[6],lab[23],flush=True)

N=[0]*68
for u,v in incid(H):
    N[u]|=1<<v; N[v]|=1<<u
@lru_cache(None)
def alpha(S):
    if not S:return 0
    T=S;h=-1
    while T:
        b=T&-T;T-=b;q=N[b.bit_length()-1]&S;d=q.bit_count()
        if d<2:return 1+alpha(S^q^b)
        if d>h:h=d;a=b;A=q
    return max(alpha(S^a),1+alpha(S^a^A))
ms=[m for m in range(8192) if not m&((m<<1)|(m>>12))]
wt=[m.bit_count() for m in ms];ix={m:i for i,m in enumerate(ms)}
tab=[]
for C in H:
    row=[];inside=(1<<68)-1-sum(1<<v for v in C)
    for m in ms:
        S=inside
        for i,u in enumerate(C):
            if m>>i&1:S &= ~N[u]
        row.append(alpha(S))
    tab.append(row)
pm={(s,t):[ix[sum(1<<((s+t*i)%13) for i in range(13) if m>>i&1)] for m in ms]
    for s,t in product(range(13),(-1,1))}
identity=[(i,1) for i in range(12)]
reflection=list(zip((6,7,8,9,11,10,0,1,2,3,5,4),(-1,-1,-1,-1,1,1)*2))
seen=set();seeds=defaultdict(list)
for D in product(range(12),range(12),range(13),(-1,1)):
    if D in seen:continue
    f,g,s,t=D;orb=set()
    for P,Q in product((identity,reflection),repeat=2):
        a,e=P[f];b,h=Q[g];u=e*s%13;v=e*t*h
        orb.update(((a,b,u,v),(b,a,-u*v%13,v)))
    assert not orb&seen and D==min(orb)
    seen.update(orb)
    a=max(tab[f][j]+tab[g][i]+wt[i] for i,j in enumerate(pm[s,t]))
    seeds[a].append(D)
assert len(seen)==3744

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstring>
extern "C" void canon(const unsigned char *p,unsigned char *out){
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
tmp=TemporaryDirectory()
src=Path(tmp.name)/"map.cpp";src.write_text(cpp)
so=src.with_suffix(".so")
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(src),"-o",str(so)],check=True)
canon=ctypes.CDLL(str(so)).canon
canon.argtypes=[ctypes.c_char_p,ctypes.c_void_p];canon.restype=None
out=ctypes.create_string_buffer(286)
def key(F):
    canon(b"".join(map(bytes,F)),out)
    return out.raw

# Also allow a merged face whose perimeter repeats vertices or edges.
# Cutting along a maximal shared private path gives a boundary WALK; test
# antipodal corner pairs, rather than assuming this walk is a simple cycle.
def flips(F,stats,mult):
    E=incid(F);across=[[None]*13 for _ in F];adj=[[] for _ in range(246)]
    for (u,v),((f,i,_),(g,j,_)) in E.items():
        across[f][i]=g;across[g][j]=f
        for b in (0,1):
            x=2*u+b;y=2*v+1-b;adj[x].append(y);adj[y].append(x)
    for f,C in enumerate(F):
        for i,g in enumerate(across[f]):
            if g<=f or across[f][i-1]==g:continue
            L=1
            while across[f][(i+L)%13]==g:L+=1
            h=13-L
            if h<=1:continue
            path=[C[(i+j)%13] for j in range(L+1)]
            a,b=path[0],path[-1]
            assert all(len(adj[2*u])==2 for u in path[1:-1])
            B=F[g];q=B.index(b)
            t=1 if B[(q-1)%13]==path[-2] else -1
            assert B[(q-t)%13]==path[-2] and B[(q+t*h)%13]==a
            R=[C[(i-j)%13] for j in range(h)]+[B[(q+t*j)%13] for j in range(h)]
            irregular=len(set(R))!=2*h
            shared=list(zip(path,path[1:]))
            for u,v in shared:
                for p in (0,1):
                    x=2*u+p;y=2*v+1-p;adj[x].remove(y);adj[y].remove(x)
            other=[c for j,c in enumerate(F) if j not in (f,g)]
            for j in range(1,h):
                if irregular:stats["possible corner shifts",L]+=mult
                T=R[j:]+R[:j];u,v=T[0],T[h]
                c=T[:h+1]+path[1:-1];d=T[h:]+[u]+path[-2:0:-1]
                if irregular and (len(set(c))!=13 or len(set(d))!=13):continue
                if L==1 and 2*v+1 in adj[2*u]:continue
                if irregular:stats["simple faces and no duplicate edge",L]+=mult
                dest=2*v+1-L%2;S={2*u};Q=S
                for _ in range(12-L):
                    Q={z for x in Q for z in adj[x]}-S
                    S=S|Q
                    if dest in S:break
                if dest in S:continue
                yield irregular,(f,i,g,L,j),other+[c,d]
            for u,v in shared:
                for p in (0,1):
                    x=2*u+p;y=2*v+1-p;adj[x].append(y);adj[y].append(x)

disk=set();extra={};legal=Counter();stats=Counter()
for A,ds in sorted(seeds.items()):
    parents={}
    for d in ds:
        k=key(double(*d))
        if k not in parents:parents[k]=[d,0]
        parents[k][1]+=1
    for d,mult in parents.values():
        for irregular,op,F in flips(double(*d),stats,mult):
            k=key(F);legal[A,irregular,op[3]]+=mult
            if irregular:extra.setdefault(k,(d,op))
            else:disk.add(k)
print("regular disk keys reproduced",len(disk),"legal moves",sum(v for (a,b,l),v in legal.items() if not b))
assert len(disk)==128338 and sum(v for (a,b,l),v in legal.items() if not b)==203630
print("repeated-perimeter stages",sorted(stats.items()))
print("additional legal moves on marked reps",sorted((k,v) for k,v in legal.items() if k[1]))
new=[k for k in extra if k not in disk]
print("repeated-perimeter keys",len(extra),"previously covered",len(extra)-len(new),
      "new",len(new),"enumeration seconds",round(monotonic()-start,1),flush=True)

def X(f,i):return 23+13*f+i
base=[[1]]
for f in range(22):
    xs=[X(f,i) for i in range(13)]
    base.append(xs);base.extend([-a,-b] for a,b in combinations(xs,2))
patterns=[[tuple(1-2*(k>>i&1) for i in range(4)) for k in range(16) if k.bit_count()%2!=p]
          for p in (0,1)]
arcs=[sum(1<<j for j in range(13) if (t-j)%13<5) for t in range(13)]
def screen(K):
    F=[tuple(v-1 for v in K[i:i+13]) for i in range(0,286,13)]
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
                for u,v,g,j,sd in tree:val[v]=(val[u]+sd*signs[g]*(1-2*(j==exc[g])))%11
                assert all((val[u]-val[v])%11 in (1,10) for u,v in E)
                for g,C in enumerate(F):
                    old=left[g];left[g]&=arcs[exc[g]]
                    removed=old^left[g]
                    while removed:
                        b=removed&-removed;removed-=b;j=b.bit_length()-1
                        assert (val[C[j]]-val[C[(j+5)%13]])%11 in (5,6)
    return bad,maps
hist=Counter();verified=0;bad_examples=[]
for k in new:
    if monotonic()-start>273:break
    bad,maps=screen(k);hist[len(bad)]+=1;verified+=maps
    if bad and len(bad_examples)<4:bad_examples.append((extra[k],bad[:8]))
print("additional key histogram (#unsettled roots,count)",sorted(hist.items()),
      "maps verified",verified,"unprocessed",len(new)-sum(hist.values()),"examples",bad_examples)
print("fully settled embedded graphs",len(disk)+hist[0],
      "root incidences",286*(len(disk)+hist[0]),"seconds",round(monotonic()-start,2))
tmp.cleanup()
```
