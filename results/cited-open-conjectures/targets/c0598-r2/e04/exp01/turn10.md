```python
import ctypes as ct
import subprocess, tempfile, time
from pathlib import Path
from itertools import permutations
from collections import Counter
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
using namespace std;
using M=unsigned;using G=array<M,24>;
M b(int i){return 1u<<i;}
int pc(M m){return __builtin_popcount(m);}
#define EACH(i,m) for(M _##i=(m);_##i;_##i&=_##i-1) for(int i=__builtin_ctz(_##i),z##i=1;z##i;z##i=0)
bool path(const G&lo,const G&hi,int v,M av,int k){
    M a=lo[v]&av;if(k==1)return a;
    EACH(w,a)if(path(lo,hi,w,av&~(hi[v]|b(w)),k-1))return true;
    return false;
}
bool p6(const G&lo,const G&hi,int n){
    for(int v=0;v<n;v++)if(path(lo,hi,v,(b(n)-1)^b(v),5))return true;
    return false;
}
G add(G H,int n,M A){EACH(i,A)H[i]|=b(n);H[n]=A;return H;}
void edge(G&H,int i,int j){H[i]|=b(j);H[j]|=b(i);}
int game(const G&lo,const G&hi,int n,int r){
    M U=b(r)-1,D[24],Q[24],S[24][24],E[24][24],F[24][24],T[24][24];
    for(int i=0;i<n;i++){D[i]=lo[i]|b(i);Q[i]=hi[i]|b(i);}
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(E[i][j]=S[i][j]=U&~(D[i]|D[j])))return 1;
    for(int t=2;;t++){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            M a=0;EACH(v,E[i][j])a|=Q[v];F[i][j]=F[j][i]=a&U;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            M a=U;EACH(v,D[i])a&=F[v][j];T[i][j]=a;
        }
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            M a=S[i][j];EACH(v,D[j])a&=T[i][v];
            if(!a)return t;
            ch|=a!=E[i][j];E[i][j]=E[j][i]=a;
        }
        if(!ch)return 0;
    }
}
int s,d,n,code[128][128];G S;using Callback=void(*)(const M*);
extern "C" void init(const M*a,int len,int degree,int* tab){
    S={};s=len;d=degree;n=s+1+d;copy(a,a+s,S.begin());
    for(M A=0;A<b(s);A++){
        G J=add(S,s+1,A|b(s));
        for(M B=0;B<b(s);B++){
            int c=0;
            for(int e=0;e<2;e++){
                G K=add(J,s+2,B|b(s)|(e?b(s+1):0));
                if(pc(K[s+1])<=d&&pc(K[s+2])<=d&&!p6(K,K,s+3))c|=1<<e;
            }
            tab[A*b(s)+B]=code[A][B]=c;
        }
    }
}
long long visits;
void go(G lo,G hi,Callback cb){
    visits++;
    for(int i=s+1;i<n;i++){
        int k=pc(lo[i]);if(k>d)return;
        if(k==d){
            EACH(j,hi[i]&~lo[i])hi[j]&=~b(i);
            hi[i]=lo[i];
        }
    }
    if(p6(lo,hi,n)||game(lo,hi,n,n))return;
    int x=-1,y=-1,best=-1;
    for(int i=s+1;i<n;i++)EACH(j,hi[i]&~lo[i]){
        int score=pc(lo[i])+pc(lo[j]);
        if(score>best){best=score;x=i;y=j;}
    }
    if(x<0){cb(lo.data());return;}
    G K=hi;K[x]^=b(y);K[y]^=b(x);go(lo,K,cb);
    edge(lo,x,y);go(lo,hi,cb);
}
extern "C" long long solveR(const M*L,Callback cb){
    G lo=S,hi=S;
    for(int j=0;j<d;j++){
        M m=L[j]|b(s);
        lo=add(lo,s+1+j,m);hi=add(hi,s+1+j,m);
        for(int i=0;i<j;i++){
            int c=code[L[i]][L[j]];
            if(c==2)edge(lo,s+1+i,s+1+j);
            if(c&2)edge(hi,s+1+i,s+1+j);
        }
    }
    visits=0;go(lo,hi,cb);return visits;
}
extern "C" int entrance(const M*a,int r,int cap,M*good,int*hist){
    G H{};copy(a,a+r,H.begin());M av=0;
    for(int i=0;i<r;i++)if(pc(H[i])<cap)av|=b(i);
    int k=0;
    for(M A=av;A;A=(A-1)&av){
        if(pc(A)>=cap)continue;
        G J=add(H,r,A);
        if(path(J,J,r,b(r)-1,4)||p6(J,J,r+1))continue;
        J=add(J,r+1,b(r));int t=game(J,J,r+2,r);
        hist[t]++;if(!t)good[k++]=A;
    }
    return k;
}
extern "C" int pairOuter(const M*a,int r,int cap,M A,M B){
    G H{};copy(a,a+r,H.begin());H=add(H,r,A);int c=0;
    for(int e=0;e<2;e++){
        G J=add(H,r+1,B|(e?b(r):0));J=add(J,r+2,b(r)|b(r+1));
        bool ok=true;for(int i=0;i<r+2;i++)if(pc(J[i])>cap)ok=false;
        if(ok&&!p6(J,J,r+3))c|=1<<e;
    }
    return c;
}
extern "C" int outerOK(const M*a,int r,int cap,const M*L,const int*flags){
    G lo{},hi{};copy(a,a+r,lo.begin());hi=lo;
    for(int i=0;i<cap;i++){
        lo=add(lo,r+i,L[i]);hi=add(hi,r+i,L[i]);
        for(int j=0;j<i;j++){
            int c=flags[i*cap+j];if(!c)return 0;
            if(c==2)edge(lo,r+i,r+j);
            if(c&2)edge(hi,r+i,r+j);
        }
    }
    M A=(b(cap)-1)<<r;
    lo=add(lo,r+cap,A);hi=add(hi,r+cap,A);int z=r+cap+1;
    for(int i=0;i<z;i++){
        int k=pc(lo[i]);if(k>cap)return 0;
        if(k==cap){EACH(j,hi[i]&~lo[i])hi[j]&=~b(i);hi[i]=lo[i];}
    }
    for(int i=0;i<z;i++)for(int j=0;j<z;j++)if(i!=j&&!(hi[i]&~(lo[j]|b(j))))return 0;
    return !p6(lo,hi,z)&&!game(lo,hi,z,r);
}
'''
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v
def comps(H):
    rest=(1<<len(H))-1
    while rest:
        C=q=rest&-rest
        while q:
            a=q&-q
            q^=a
            t=H[a.bit_length()-1]&~C
            C|=t
            q|=t
        yield C
        rest^=C
def hard(H,C):
    while C.bit_count()>1:
        D={v:(H[v]|1<<v)&C for v in bits(C)}
        v=next((v for v in D if any(w!=v and not D[v]&~D[w] for w in D)),None)
        if v is None:return True
        C^=1<<v
    return False

uint=ct.c_uint
ip=ct.POINTER(ct.c_int)
up=ct.POINTER(uint)
callback=ct.CFUNCTYPE(None,up)
def arr(xs):
    return (uint*len(xs))(*xs)

def run(lib,H,C,d,cap,deadline):
    s=len(H); n=s+d+1; size=1<<s
    tab=(ct.c_int*(size*size))()
    lib.init(arr(H),s,d,tab)
    pair=lambda a,b:tab[a*size+b]
    # Include singleton types even if two copies cannot coexist.
    types=[A for A in range(size) if A.bit_count()<d and (pair(A,0) or A==0)]
    # A fictitious zero type could itself create a P6, so explicitly
    # determine single-type legality instead of relying on this pair test.
    def path(v,av,k,J):
        return bool(av&J[v]) if k==1 else any(path(w,av&~(J[v]|1<<w),k-1,J) for w in bits(av&J[v]))
    def legal(A):
        J=[m|((A>>i&1)<<(s+1)) for i,m in enumerate(H)]+[1<<(s+1),A|1<<s]
        return not any(path(v,((1<<len(J))-1)^(1<<v),5,J) for v in range(len(J)))
    types=[A for A in range(size) if A.bit_count()<d and legal(A)]
    V=IDPool(); cnf=[]; defined={}
    def OR(xs):
        key=tuple(sorted(set(xs)))
        if key not in defined:
            z=V.id();defined[key]=z
            cnf.append([-z,*key]);cnf.extend([z,-x] for x in key)
        return defined[key]
    def AND(xs):return -OR([-x for x in xs])
    def mult(A,k):return V.id(("m",A,k))
    def atmost(xs,k):
        if k<0:cnf.append([])
        elif k<len(xs):cnf.extend(CardEnc.atmost(xs,k,vpool=V,encoding=EncType.seqcounter).clauses)
    for A in types:
        for k in range(2,d+1):cnf.append([-mult(A,k),mult(A,k-1)])
    copies=[mult(A,k) for A in types for k in range(1,d+1)]
    cnf.extend(CardEnc.equals(copies,d,vpool=V,encoding=EncType.seqcounter).clauses)
    for i in range(s):
        atmost([mult(A,k) for A in types if A>>i&1 for k in range(1,d+1)],d-H[i].bit_count())
    for S in comps(H):cnf.append([mult(A,1) for A in types if A&S])
    for i,A in enumerate(types):
        for B in types[i:]:
            if not pair(A,B):
                cnf.append([-mult(A,2)] if A==B else [-mult(A,1),-mult(B,1)])
    D=[a|1<<i for i,a in enumerate(H)]
    h=s
    T={A:s+1+i for i,A in enumerate(types)}
    inv={v:A for A,v in T.items()}
    pos=list(range(s+1+len(types)))
    active=lambda p:[mult(inv[p],1)] if p in inv else []
    adj=[{v} for v in pos]
    for v in range(s):adj[v].update(bits(H[v]))
    for A,v in T.items():
        adj[h].add(v);adj[v].add(h)
        for i in bits(A):adj[i].add(v);adj[v].add(i)
        adj[v].update(T[B] for B in types if A!=B and pair(A,B)==2)
    foot=D+[0]+types
    E=lambda v,r:V.id(("e",v,r))
    for v in pos:
        cnf.append([-x for x in active(v)]+[E(v,r) for r in bits(C)])
        for r in bits(C):
            if foot[v]>>r&1:cnf.append([-E(v,r)])
    backs={};rests={};releases={}
    def back(p,S):
        S&=C
        if (p,S) not in backs:backs[p,S]=OR([E(p,r) for r in bits(S)])
        return backs[p,S]
    def reset(w,S):
        S&=C
        if (w,S) not in rests:
            rests[w,S]=AND([OR([-a for a in active(p)]+[back(p,S)]) for p in adj[w]])
        return rests[w,S]
    def release(w,Y,r):
        key=w,Y,r
        if key not in releases:
            opts=[reset(w,D[q]) for q in bits(C&D[r]&~(foot[w]|Y))]
            if w!=h:
                for A in types:
                    if not(A>>r&1) or (w<s and A>>w&1):continue
                    if pair(Y,A)==2 or (w in inv and pair(inv[w],A)==2):continue
                    need=1+int(A==Y or inv.get(w)==A)
                    opts.append(AND([mult(A,need),reset(w,A)]))
            releases[key]=OR(opts)
        return releases[key]
    for v in pos:
        starts=C&~foot[v]
        for r in bits(starts):
            if v<s and starts==1<<r:
                cnf.append([-E(v,r)]+[mult(A,1) for A in types if A>>r&1])
            for w in adj[v]:
                prem=[-E(v,r)]+[-x for x in active(w)]
                cnf.append(prem+[back(w,D[r])])
                for Y in types:cnf.append(prem+[-mult(Y,1),release(w,Y,r)])
    def image(a,p):return sum(1<<p[i] for i in bits(a))
    aut=[{A:image(A,p) for A in types} for p in permutations(range(s))
         if all(image(H[i],p)==H[p[i]] for i in range(s))]
    stats=Counter();hist=Counter();seen={}
    def outer(R):
        histo=(ct.c_int*256)();out=(uint*(1<<n))();a=arr(R)
        count=lib.entrance(a,n,cap,out,histo)
        hist.update({i:m for i,m in enumerate(histo) if m})
        if not count:return
        stats["R_with_type"]+=1
        good=sorted(out[:count])
        pc={(x,y):lib.pairOuter(a,n,cap,x,y) for i,x in enumerate(good) for y in good[i:]}
        budget=[cap-x.bit_count() for x in R]
        def extend(L,first):
            if len(L)==cap:
                stats["degree_pair_layouts"]+=1
                flags=(ct.c_int*(cap*cap))()
                for i,x in enumerate(L):
                    for j,y in enumerate(L[:i]):flags[i*cap+j]=pc[y,x]
                if lib.outerOK(a,n,cap,arr(L),flags):
                    stats["pending_layouts"]+=1
                    if stats["pending_layouts"]<=4:
                        print("PENDING",*[hex(m) for m in R],";",*[hex(m) for m in L],flush=True)
                return
            for j in range(first,len(good)):
                A=good[j]
                if any(budget[i]==0 for i in bits(A)) or any(not pc[x,A] for x in L):continue
                for i in bits(A):budget[i]-=1
                extend(L+(A,),j)
                for i in bits(A):budget[i]+=1
        extend((),0)
    @callback
    def accept(ptr):
        R=tuple(ptr[:n]);stats["hard_leaves"]+=1
        G=nx.Graph();G.add_nodes_from(range(n))
        G.add_edges_from((i,j) for i,m in enumerate(R) for j in bits(m) if i<j)
        key=tuple(sorted(m.bit_count() for m in R))
        bucket=seen.setdefault(key,[])
        if any(nx.is_isomorphic(G,F) for F in bucket):return
        bucket.append(G);stats["distinct_hard"]+=1;outer(R)
    with Solver(name="cadical195",bootstrap_with=cnf) as sol:
        while time.monotonic()<deadline:
            sol.conf_budget(10000);res=sol.solve_limited()
            if res is None:continue
            if not res:return "EXHAUSTED",dict(stats),dict(hist)
            positive={v for v in sol.get_model() if v>0}
            L=tuple(A for A in types for k in range(1,d+1) if mult(A,k) in positive)
            assert len(L)==d
            orbit={tuple(sorted(f[A] for A in L)) for f in aut}
            for Q in orbit:sol.add_clause([-mult(A,k) for A,k in Counter(Q).items()])
            stats["multiset_orbits"]+=1
            stats["completion_nodes"]+=lib.solveR(arr(L),accept)
    return "PARTIAL",dict(stats),dict(hist)

with tempfile.TemporaryDirectory(prefix="guard22-") as tmp:
    p=Path(tmp);(p/"core.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","-shared","-fPIC",str(p/"core.cpp"),"-o",str(p/"core.so")],check=True)
    lib=ct.CDLL(str(p/"core.so"))
    lib.init.argtypes=[up,ct.c_int,ct.c_int,ip]
    lib.solveR.argtypes=[up,callback];lib.solveR.restype=ct.c_longlong
    lib.entrance.argtypes=[up,ct.c_int,ct.c_int,up,ip]
    lib.pairOuter.argtypes=[up,ct.c_int,ct.c_int,uint,uint]
    lib.outerOK.argtypes=[up,ct.c_int,ct.c_int,up,ip]
    stop=time.monotonic()+272
    templates=[]
    for G in nx.graph_atlas_g():
        if len(G)!=6:continue
        H=tuple(sum(1<<j for j in G[i]) for i in range(6))
        C=next((c for c in comps(H) if hard(H,c)),None)
        if C is not None:templates.append((nx.to_graph6_bytes(G,header=False).strip().decode(),H,C))
    templates.sort(key=lambda t:(t[0] not in ("EhEG","ElEG","EheO","Ehc?","Ehd?"),t[0]))
    total=Counter()
    for name,H,C in templates:
        now=time.monotonic()
        if now>=stop-2:break
        state,stats,hist=run(lib,H,C,7,7,min(stop,now+22))
        total[state]+=1
        print("14-vertex residual, internal degree 7, S="+name,state,stats,"entrance times:",hist,flush=True)
    print("Template coverage:",dict(total),"of",len(templates),flush=True)
```
