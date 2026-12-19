```python
import ctypes as ct
import itertools as it
import pathlib, subprocess, tempfile, time
from collections import Counter
import numpy as np
from pysat.solvers import Solver

t0=time.monotonic()
def elapsed(): return round(time.monotonic()-t0,2)

# A cap signature is a bitset of endpoint-colour orbits. Grouping by their
# intersection permits skipping a whole rectangle of cap pairs with one witness.
native=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr int K=10376, W=(K+63)/64, P=120;
using Sig=array<U,W>;
inline bool has(const U *s,int v){return (s[v>>6]>>(v&63))&1;}
inline void put(U *s,int v){s[v>>6]|=U(1)<<(v&63);}
inline bool disjoint(const U *a,const U *b){
    for(int w=0;w<W;w++)if(a[w]&b[w])return false;
    return true;
}
inline int sizeS(const U *s){
    int n=0;for(int w=0;w<W;w++)n+=__builtin_popcountll(s[w]);return n;
}
template<class F> void each(const U *s,F f){
    for(int w=0;w<W;w++)for(U x=s[w];x;x&=x-1)f(w*64+__builtin_ctzll(x));
}
static int N,A[16][3],deg[16],ord[16],prevs[16][3],nb[16],trip[16][16][3],nt[16];
static int c[16],pd[4][4],epoch,seen[K];
static const int16_t *orb,*expn;
static U *dest;
void dfs(int i,int used){
    if(i==N){
        int code=0;
        for(int v=N-1;v>=N-5;v--){
            int a=c[v],b=c[A[v][0]],d=c[A[v][1]];
            code=12*code+pd[a][b==d?b:6-a-b-d];
        }
        int t=orb[code];
        if(seen[t]!=epoch){
            seen[t]=epoch;
            for(int j=0;j<32;j++)put(dest,expn[32*t+j]);
        }
        return;
    }
    int v=ord[i],ban=0;
    for(int j=0;j<nb[i];j++)ban|=1<<c[prevs[i][j]];
    for(int h=0;h<min(used+1,4);h++)if(!(ban&(1<<h))){
        c[v]=h;bool ok=true;
        for(int j=0;j<nt[i];j++){
            auto s=trip[i][j];int a=c[s[0]],b=c[s[1]],d=c[s[2]];
            if((a==b)+(a==d)+(b==d)!=1){ok=false;break;}
        }
        if(ok)dfs(i+1,max(used,h+1));
    }
}
extern "C" void init(const int16_t *o,const int16_t *ex){
    orb=o;expn=ex;int h=0;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)pd[a][b]=h++;
}
extern "C" void signature(int n,const unsigned char *e,U *s){
    dest=s;N=n;epoch++;memset(deg,0,sizeof(deg));memset(nb,0,sizeof(nb));memset(nt,0,sizeof(nt));
    for(int j=0;j<3*n-5;j+=2){
        int a=e[j],b=e[j+1];A[a][deg[a]++]=b;A[b][deg[b]++]=a;
    }
    int rank[16]={},mask=0;
    for(int i=0;i<n;i++){
        int best=-1,bv=-1;
        for(int v=0;v<n;v++)if(!(mask&(1<<v))){
            int links=0,closes=0;
            for(int j=0;j<deg[v];j++){
                int w=A[v][j];links+=(mask>>w)&1;
                if(deg[w]==3){
                    bool final=true;
                    for(int l=0;l<3;l++)if(A[w][l]!=v && !(mask&(1<<A[w][l])))final=false;
                    closes+=final;
                }
            }
            int score=6*links+3*closes+deg[v];
            if(score>best){best=score;bv=v;}
        }
        ord[i]=bv;rank[bv]=i;
        for(int j=0;j<deg[bv];j++)if(mask&(1<<A[bv][j]))prevs[i][nb[i]++]=A[bv][j];
        mask|=1<<bv;
    }
    for(int v=0;v<n;v++)if(deg[v]==3){
        int k=max({rank[A[v][0]],rank[A[v][1]],rank[A[v][2]]});
        memcpy(trip[k][nt[k]++],A[v],3*sizeof(int));
    }
    dfs(0,0);
}
struct Group{Sig core;vector<int> ids,states;};
struct Miss{int l,r,k;};
static vector<Miss> misses;
extern "C" int getmiss(int j,int *out){
    auto m=misses.at(j);out[0]=m.l;out[1]=m.r;out[2]=m.k;return 0;
}
extern "C" int search(int n,const U *S,const int16_t *rev,const int *inv){
    vector<int> ids,sizes(n);
    for(int i=0;i<n;i++)if((sizes[i]=sizeS(S+i*W)))ids.push_back(i);
    stable_sort(ids.begin(),ids.end(),[&](int a,int b){return sizes[a]<sizes[b];});
    vector<Group> G;
    constexpr int target=384;
    for(int i:ids){
        const U *s=S+i*W;
        int g=0;
        for(;g<(int)G.size();g++){
            auto &a=G[g].core;
            int k=0;
            for(int w=0;w<W;w++)k+=__builtin_popcountll(a[w]&s[w]);
            if(k>=target){
                for(int w=0;w<W;w++)a[w]&=s[w];
                break;
            }
        }
        if(g==(int)G.size()){
            G.emplace_back();memcpy(G.back().core.data(),s,W*sizeof(U));
        }
        G[g].ids.push_back(i);
    }
    int mx=0;
    for(auto &g:G){
        each(g.core.data(),[&](int t){g.states.push_back(t);});
        mx=max(mx,(int)g.ids.size());
    }
    printf("feasible caps / common-core groups / largest group: %zu %zu %d\n",ids.size(),G.size(),mx);fflush(stdout);
    vector<array<U,2>> good(K);
    array<Sig,P> rc;
    vector<int> L,R;
    Sig lc;
    long long direct=0,covered_pairs=0;
    for(int g=0;g<(int)G.size();g++){
        fill(good.begin(),good.end(),array<U,2>{0,0});
        for(int k=0;k<P;k++){
            rc[k].fill(0);
            const auto back=rev+inv[k]*K;
            U bit=U(1)<<(k&63);
            for(int b:G[g].states){
                int a=back[b];
                put(rc[k].data(),a);good[a][k>>6]|=bit;
            }
        }
        for(int h=0;h<=g;h++){
            auto &lhs=G[h],&rhs=G[g];
            long long x=lhs.ids.size(),y=rhs.ids.size();
            covered_pairs+=h==g?x*(x+1)/2:x*y;
            U residual[2]={~U(0),(U(1)<<56)-1};
            for(int t:lhs.states){
                residual[0]&=~good[t][0];residual[1]&=~good[t][1];
                if(!(residual[0]|residual[1]))break;
            }
            for(int half=0;half<2;half++)for(U u=residual[half];u;u&=u-1){
                int k=half*64+__builtin_ctzll(u);
                const auto f=rev+k*K;
                L.clear();
                for(int i:lhs.ids)if(disjoint(S+i*W,rc[k].data()))L.push_back(i);
                if(L.empty())continue;
                lc.fill(0);for(int t:lhs.states)put(lc.data(),f[t]);
                R.clear();for(int j:rhs.ids)if(disjoint(S+j*W,lc.data()))R.push_back(j);
                for(int i:L)for(int j:R){
                    if(g==h && i>j)continue;
                    direct++;
                    const U *a=S+i*W,*b=S+j*W;
                    bool found=false;
                    for(int w=0;w<W&&!found;w++)for(U z=a[w];z;z&=z-1)
                        if(has(b,f[64*w+__builtin_ctzll(z)])){found=true;break;}
                    if(!found)misses.push_back({i,j,k});
                }
            }
        }
        if((g+1)%500==0 || g+1==(int)G.size()){
            printf("right groups / accounted matchings / direct refinements / misses: %d %lld %lld %zu\n",
                g+1,120*covered_pairs,direct,misses.size());fflush(stdout);
        }
    }
    if(covered_pairs!=(long long)ids.size()*(ids.size()+1)/2)return -1;
    return misses.size();
}
'''
tmp=tempfile.TemporaryDirectory()
src=pathlib.Path(tmp.name)/"s.cpp"
lib=src.with_suffix(".so")
src.write_text(native)
subprocess.run(["g++","-std=c++17","-O3","-march=native","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
dll=ct.CDLL(str(lib))
ptr=ct.c_void_p
dll.init.argtypes=[ptr,ptr]
dll.signature.argtypes=[ct.c_int,ct.c_char_p,ptr]
dll.search.argtypes=[ct.c_int,ptr,ptr,ptr]
dll.getmiss.argtypes=[ct.c_int,ptr]

perms=list(it.permutations(range(5)))
inv=np.array([perms.index(tuple(p.index(i) for i in range(5))) for p in perms],dtype=np.int32)
pairs=list(it.permutations(range(4),2))
pd={ab:i for i,ab in enumerate(pairs)}
wt=12**np.arange(5,dtype=np.int32)
digits=np.arange(12**5,dtype=np.int32)[:,None]//wt%12
least=np.arange(12**5,dtype=np.int32)
for g in it.permutations(range(4)):
    lut=np.array([pd[g[a],g[b]] for a,b in pairs],dtype=np.int32)
    np.minimum(least,lut[digits]@wt,out=least)
reps=np.unique(least)
orbit=np.searchsorted(reps,least).astype(np.int16)
D=digits[reps]
K=len(D)
assert K==10376
swap=np.array([pd[b,a] for a,b in pairs],dtype=np.int32)
rev=np.ascontiguousarray([orbit[swap[D[:,p]]@wt] for p in perms])
for k in range(120):
    assert np.array_equal(rev[inv[k],rev[k]],np.arange(K))
allow=np.array([[pd[a,x] for x in range(4) if x not in (a,f)] for a,f in pairs],dtype=np.int32)
expn=np.ascontiguousarray(np.stack([orbit[allow[D,b]@wt] for b in it.product(range(2),repeat=5)],axis=1))
dll.init(orbit.ctypes.data,expn.ctypes.data)

def canon(E,maps=False):
    n=1+max(map(max,E))
    A=[[0]*n for _ in range(n)]
    for a,b in E:
        A[a][b]+=1
        A[b][a]+=1
    best,fs=None,[]
    def visit(cells):
        nonlocal best,fs
        while True:
            out=[]
            for cell in cells:
                bins={}
                for v in cell:
                    key=(A[v][v],)+tuple(sum(A[v][w] for w in s) for s in cells)
                    bins.setdefault(key,[]).append(v)
                out.extend(bins[k] for k in sorted(bins))
            if len(cells)==len(out): break
            cells=out
        choices=[(len(s),i) for i,s in enumerate(cells) if len(s)>1]
        if choices:
            _,i=min(choices)
            for v in cells[i]:
                visit(cells[:i]+[[v],[w for w in cells[i] if w!=v]]+cells[i+1:])
        else:
            f={s[0]:i for i,s in enumerate(cells)}
            code=tuple(sorted(tuple(sorted((f[a],f[b]))) for a,b in E))
            if best is None or code<best: best,fs=code,[f]
            elif maps and code==best: fs.append(f)
    visit([list(range(n))])
    return (best,fs) if maps else best

def successors(kernels):
    found=set()
    for E in kernels:
        x=1+max(map(max,E)); y=x+1
        for i,(a,b) in enumerate(E):
            T=E[:i]+E[i+1:]
            found.add(canon(T+((a,x),(x,b),(x,y),(y,y))))
            found.add(canon(T+((a,x),(x,y),(x,y),(y,b))))
            for j in range(i+1,len(E)):
                c,d=E[j]
                T=E[:i]+E[i+1:j]+E[j+1:]
                found.add(canon(T+((a,x),(x,b),(c,y),(y,d),(x,y))))
    return sorted(found)

def generate():
    yield 5,bytes([0,1,1,2,2,3,3,4,4,0])
    kernels=sorted({canon(((0,1),)*3),canon(((0,0),(0,1),(1,1)))})
    for n in (2,4,6,8,10):
        for E in kernels:
            code,aut=canon(E,True)
            assert code==E
            m=len(E)
            duplicate=[i>0 and E[i]==E[i-1] for i in range(m)]
            low=[max(2*(a==b),int(duplicate[i])) for i,(a,b) in enumerate(E)]
            if sum(low)>5: continue
            suffix=[sum(low[i:]) for i in range(m+1)]
            orders=set()
            for f in aut:
                mapped=[tuple(sorted((f[a],f[b]))) for a,b in E]
                orders.add(tuple(sorted(range(m),key=mapped.__getitem__)))
            orders.discard(tuple(range(m)))
            seen=set()
            L=[0]*m
            def rec(i,left):
                if i==m:
                    if left: return
                    key=tuple(L)
                    if key in seen: return
                    for p in orders: seen.add(tuple(L[j] for j in p))
                    h=n;e=bytearray()
                    for (a,b),l in zip(E,L):
                        for _ in range(l):
                            e.extend((a,h));a=h;h+=1
                        e.extend((a,b))
                    yield h,bytes(e)
                    return
                lb=max(low[i],L[i-1] if duplicate[i] else 0)
                ub=left-suffix[i+1]
                for l in range(max(lb,left) if i+1==m else lb,ub+1):
                    L[i]=l
                    yield from rec(i+1,left-l)
            yield from rec(0,5)
        if n<10: kernels=successors(kernels)

expected={5:1,7:6,9:52,11:536,13:6374,15:86577}
S=np.zeros((sum(expected.values()),(K+63)//64),dtype=np.uint64)
caps=[];counts=Counter()
for n,e in generate():
    i=len(caps)
    dll.signature(n,e,S[i].ctypes.data)
    caps.append((n,e))
    counts[n]+=1
    if counts[n]==expected[n]:
        rows=S[i+1-counts[n]:i+1].view(np.uint8)
        lut=np.array([j.bit_count() for j in range(256)],dtype=np.uint8)
        sizes=np.concatenate([lut[a].sum(axis=1) for a in np.array_split(rows,1+len(rows)//1000)])
        print("order/caps/empty/min-positive/median/max/elapsed",n,counts[n],
              int((sizes==0).sum()),int(sizes[sizes>0].min()),int(np.median(sizes)),
              int(sizes.max()),elapsed(),flush=True)
assert counts==expected
for state,bit in zip(D,np.unpackbits(S[0].view(np.uint8),bitorder="little")):
    a,b=zip(*(pairs[d] for d in state))
    assert bool(bit)==all(a[i]!=a[(i+1)%5] and len({a[i-1],a[(i+1)%5],b[i]})==2 for i in range(5))
feas=Counter(n for (n,e),ok in zip(caps,S.any(axis=1)) if ok)
print("individually feasible",sorted(feas.items()),"elapsed",elapsed(),flush=True)
assert sum(feas.values())==93487

def expand_cap(cap):
    n,e=cap
    return n,list(zip(e[::2],e[1::2])),list(range(n-5,n))

def unrestricted(i,j,k):
    n,E,T=expand_cap(caps[i]); m,F,U=expand_cap(caps[j]); p=perms[k]
    J=E+[(n+a,n+b) for a,b in F]+[(T[p[r]],n+U[r]) for r in range(5)]
    N=n+m
    A=[[] for _ in range(N)]
    for a,b in J:
        A[a].append(b);A[b].append(a)
    assert all(len(s)==len(set(s))==3 for s in A)
    q={ab:h+1 for h,ab in enumerate(it.combinations(range(N),2))}
    def eq(a,b): return q[min(a,b),max(a,b)]
    C=[[-eq(a,b)] for a,b in J]
    for a,b,d in it.combinations(range(N),3):
        x,y,z=eq(a,b),eq(a,d),eq(b,d)
        C.extend(([-x,-y,z],[-x,y,-z],[x,-y,-z]))
    for a,b,d in A:
        x,y,z=eq(a,b),eq(a,d),eq(b,d)
        C.extend(([x,y,z],[-x,-y],[-x,-z],[-y,-z]))
    with Solver(name='g4',bootstrap_with=C) as s:
        if not s.solve(): return False
        M=set(s.get_model())
    c=[min([v]+[w for w in range(v) if eq(w,v) in M]) for v in range(N)]
    assert all(c[a]!=c[b] for a,b in J) and all(len({c[w] for w in v})==2 for v in A)
    print("HIT caps",expand_cap(caps[i]),expand_cap(caps[j]),"right->left",p,
          "colouring left then right",c,flush=True)
    order=[]
    while len(order)<N:
        order.append(max(set(range(N))-set(order),key=lambda v:(sum(w in order for w in A[v]),-v)))
    profile=[0]*(N+1); col=[-1]*N
    def rec(d):
        profile[d]+=1
        if d==N: return
        v=order[d]
        for h in range(4):
            if any(col[w]==h for w in A[v]): continue
            col[v]=h
            if all(-1 in (z:={col[w] for w in A[u]}) or len(z)==2 for u in A[v]): rec(d+1)
            col[v]=-1
    rec(0)
    assert profile[-1]==0
    print("independent exhaustive four-colour order and depth counts",order,profile,flush=True)
    return True

nm=dll.search(len(caps),S.ctypes.data,rev.ctypes.data,inv.ctypes.data)
assert nm>=0
miss=Counter(); badpairs=set(); hits=0
raw=np.empty(3,dtype=np.int32)
for h in range(nm):
    dll.getmiss(h,raw.ctypes.data)
    i,j,k=map(int,raw)
    a=np.unpackbits(S[i].view(np.uint8),bitorder="little")[:K]
    b=np.unpackbits(S[j].view(np.uint8),bitorder="little")[:K]
    assert not (a & b[rev[k]]).any()
    miss[tuple(sorted((caps[i][0],caps[j][0])))]+=1
    badpairs.add(tuple(sorted((i,j))))
    hits+=unrestricted(i,j,k)
    if hits: break
assert hits or miss[5,9]==20
print("four-UNSAT by cap orders",sorted(miss.items()),"affected cap pairs",len(badpairs))
s=sum(feas.values())
print("all relative matchings / four-UNSAT / unrestricted-feasible hits:",
      120*s*(s+1)//2,nm,hits,"elapsed",elapsed(),flush=True)
```
