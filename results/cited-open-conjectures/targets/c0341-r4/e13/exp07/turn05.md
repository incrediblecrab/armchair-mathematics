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
def adjacency(E,n):
    N=[0]*n
    for u,v in E:
        N[u]|=1<<v; N[v]|=1<<u
    return N
def pricer(N):
    @lru_cache(None)
    def alpha(S):
        if not S:return 0
        T=S; h=-1
        while T:
            b=T&-T; T-=b; q=N[b.bit_length()-1]&S; d=q.bit_count()
            if d<2:return 1+alpha(S^q^b)
            if d>h:h=d;a=b;A=q
        return max(alpha(S^a),1+alpha(S^a^A))
    return alpha

N=adjacency(incid(H),68);alpha=pricer(N)
ms=[m for m in range(8192) if not m&((m<<1)|(m>>12))]
wt=[m.bit_count() for m in ms];index={v:i for i,v in enumerate(ms)}
tab=[]
for C in H:
    row=[]; inner=(1<<68)-1-sum(1<<v for v in C)
    for m in ms:
        S=inner
        for i,u in enumerate(C):
            if m>>i&1:S &= ~N[u]
        row.append(alpha(S))
    tab.append(row)
pm={(s,t):[index[sum(1<<((s+t*i)%13) for i in range(13) if m>>i&1)] for m in ms]
    for s,t in product(range(13),(-1,1))}
identity=[(i,1) for i in range(12)]
reflection=list(zip((6,7,8,9,11,10,0,1,2,3,5,4),(-1,-1,-1,-1,1,1)*2))
seen=set();seeds=defaultdict(list)
for f,g,s,t in product(range(12),range(12),range(13),(-1,1)):
    D=f,g,s,t
    if D in seen:continue
    orbit=set()
    for P,Q in product((identity,reflection),repeat=2):
        a,e=P[f];b,h=Q[g];u=e*s%13;v=e*t*h
        orbit.update(((a,b,u,v),(b,a,-u*v%13,v)))
    assert not orbit&seen and D==min(orbit)
    seen.update(orbit)
    A=max(tab[f][j]+tab[g][i]+wt[i] for i,j in enumerate(pm[s,t]))
    seeds[A].append(D)
assert len(seen)==3744
def double(f,g,s,t):
    D={u:H[f][(s+t*i)%13] for i,u in enumerate(H[g])}
    D.update((u,68+i) for i,u in enumerate(sorted(set(range(68))-D.keys())))
    return [c[:] for i,c in enumerate(H) if i!=f]+[[D[v] for v in c] for i,c in enumerate(H) if i!=g]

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
extern "C" int verify(const unsigned char *p,const unsigned char *exc){
    int val[123],remaining=22;
    std::fill(val,val+123,-1);
    val[p[0]]=0;
    bool done[22]={};
    while(remaining){
        int old=remaining;
        for(int f=0;f<22;f++)if(!done[f]){
            const unsigned char *C=p+13*f;
            int j=0;while(j<13 && val[C[j]]<0)j++;
            if(j==13)continue;
            int t=exc[f]%13,sign=exc[f]<13?1:-1;
            for(int step=0;step<13;step++){
                int k=(j+1)%13,a=(val[C[j]]+11+sign*(j==t?-1:1))%11;
                if(val[C[k]]>=0 && val[C[k]]!=a)return 0;
                val[C[k]]=a;j=k;
            }
            done[f]=true;--remaining;
        }
        if(remaining==old)return 0;
    }
    for(int f=0;f<22;f++)for(int j=0;j<13;j++){
        const unsigned char *C=p+13*f;
        int d=(11+val[C[j]]-val[C[(j+1)%13]])%11;
        if(d!=1 && d!=10)return 0;
        if((exc[f]%13-j+13)%13>=5){
            d=(11+val[C[j]]-val[C[(j+5)%13]])%11;
            if(d!=5 && d!=6)return 0;
        }
    }
    return 1;
}
'''
tmp=TemporaryDirectory()
src=Path(tmp.name)/"check.cpp";src.write_text(cpp)
so=src.with_suffix(".so")
subprocess.run(["g++","-std=c++17","-O3","-shared","-fPIC",str(src),"-o",str(so)],check=True)
lib=ctypes.CDLL(str(so))
lib.canon.argtypes=[ctypes.c_char_p,ctypes.c_void_p];lib.canon.restype=None
lib.verify.argtypes=[ctypes.c_char_p,ctypes.c_char_p];lib.verify.restype=ctypes.c_int
out=ctypes.create_string_buffer(286)
def encode(F):return b"".join(map(bytes,F))
def key(F):
    lib.canon(encode(F),out)
    return out.raw
def close(adj,u,v,limit):
    S={u};Q=S
    for _ in range(limit):
        Q={w for x in Q for w in adj[x]}-S
        if v in Q:return True
        S=S|Q
    return False
def flips(F):
    E=incid(F); shared=defaultdict(list);adj=[[] for _ in range(246)]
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
        a,b=ends;path=[a];prev=-1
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
def screen(F):
    E=incid(F);cnf=base[:];p=encode(F)
    for (f,i,d),(g,j,e) in E.values():
        u,v,w,x=1+f,X(f,i),1+g,X(g,j)
        cnf.extend([a*u,b*v,c*w,h*x] for a,b,c,h in patterns[d!=e])
    left=[8191]*22;bad=[];maps=0
    with Solver(name="g4",bootstrap_with=cnf) as S:
        for f in range(22):
            while left[f]:
                b=left[f]&-left[f];i=b.bit_length()-1
                if not S.solve(assumptions=[-X(f,(i+j)%13) for j in range(5)]):
                    left[f]^=b;bad.append((f,i));continue
                M=S.get_model();maps+=1
                exc=[next(j for j,v in enumerate(M[22+13*g:35+13*g]) if v>0) for g in range(22)]
                assert lib.verify(p,bytes(t+13*(M[g]<0) for g,t in enumerate(exc)))==1
                for g,t in enumerate(exc):left[g]&=arcs[t]
    return bad,maps

# A conditional independent-set price on the previously verified 730-vertex example.
D=(0,0,2,1);op=(0,3,1,2)
P=next(P for desc,P in flips(double(*D)) if desc==op)
u,v=P[0][0],P[0][5]
PN=adjacency(incid(P),123);price=pricer(PN)
inner=(1<<123)-1-(1<<u)-(1<<v)
private={(a,b):price(inner & ~(PN[u] if a else 0) & ~(PN[v] if b else 0))
         for a,b in product((0,1),repeat=2)}
values=[m.bit_count()+sum(private[m>>i&1,m>>j&1] for i,j in combinations(range(4),2)) for m in range(16)]
print("example",D,op,(u,v),"private alpha",private,"assembled prices by mask",values,flush=True)

parents={}
for A,ds in sorted(seeds.items()):
    groups={}
    for D in ds:
        k=key(double(*D))
        if k not in groups:groups[k]=[D,0]
        groups[k][1]+=1
    parents[A]=list(groups.values())
print("seed orbits and distinct unmarked embedded parents",
      [(a,len(seeds[a]),len(groups)) for a,groups in parents.items()],flush=True)

keys=set();fresh=Counter();raw=Counter();hist=Counter();mapcount=0;bad_examples=[]
for A,groups in parents.items():
    for idx,(D,mult) in enumerate(groups):
        for op,P in flips(double(*D)):
            raw[A,op[2]]+=mult
            k=key(P)
            if k in keys:continue
            keys.add(k);fresh[A,op[2]]+=1
            if A==56:continue  # Every key in this stratum was verified in turn 4.
            bad,nm=screen(P);mapcount+=nm;hist[len(bad)]+=1
            if bad and len(bad_examples)<12:bad_examples.append((D,op,len(bad),bad[:8]))
        if (idx+1)%30==0:
            print("progress",A,idx+1,len(groups),"keys",len(keys),"seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>273:
            print("STOP after",A,idx+1,"of",len(groups),"fresh",sorted(fresh.items()),
                  "raw",sorted(raw.items()),"additional SAT histogram",sorted(hist.items()),
                  "verified maps",mapcount,"examples",bad_examples,flush=True)
            tmp.cleanup()
            raise SystemExit
    if A==56:assert len(keys)==52651
    print("finished alpha",A,"keys",len(keys),"seconds",round(monotonic()-start,1),flush=True)
print("complete: legal moves on marked-seam reps",sorted(raw.items()))
print("fresh keys by group",sorted(fresh.items()),"total",len(keys))
print("additional SAT histogram",sorted(hist.items()),"verified maps",mapcount,"unresolved examples",bad_examples)
print("face starts per map",22*13,"total tested map/face/start choices",len(keys)*22*13)
print("seconds",round(monotonic()-start,2))
tmp.cleanup()
```
