```python
from ctypes import CDLL, POINTER, CFUNCTYPE, c_int, c_longlong
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
from math import comb
import subprocess
import networkx as nx

# Regenerate all three productive internal-degree-six cases, including
# the three attachable leaves omitted from the previous printout.
src = r'''
#include <algorithm>
#include <array>
#include <vector>
using namespace std;
using A=array<int,24>;
int ix(int z){return __builtin_ctz((unsigned)z);}
int wt(int z){return __builtin_popcount((unsigned)z);}
void edge(A& a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
bool path(const int* a,int* p,int k,int avail){
    if(k==6)return true;
    int i=p[k-1];
    for(int z=a[i]&avail;z;z&=z-1){
        p[k]=ix(z);if(path(a,p,k+1,avail&~a[i]))return true;
    }
    return false;
}
bool p6(const int* a,int n,int* p){
    for(int i=0;i<n;i++){p[0]=i;if(path(a,p,1,((1<<n)-1)^(1<<i)))return true;}
    return false;
}
extern "C" int haspath(const int* a,int n){int p[6];return p6(a,n,p);}
bool one(const A& a,int n,int B){
    int w[24],t[24];
    for(int i=0;i<n;i++)w[i]=(a[i]|1<<i)&B;
    for(;;){
        for(int i=0;i<n;i++){
            if(w[i]==B)return true;
            int bad=B^w[i];for(int z=bad;z;z&=z-1)bad|=a[ix(z)];
            t[i]=B&~bad;
        }
        bool ch=false;
        for(int i=0;i<n;i++){
            int u=w[i]|t[i];for(int z=a[i];z;z&=z-1)u|=t[ix(z)];
            ch|=u!=w[i];w[i]=u;
        }
        if(!ch)return false;
    }
}
extern "C" int two(const int* l,const int* h,int n,int R){
    int N[24],w[24][24],t[24][24],f[24][24];
    for(int i=0;i<n;i++)N[i]=l[i]|1<<i;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        int z=(N[i]|N[j])&R;if(z==R)return 1;w[i][j]=w[j][i]=z;
    }
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int bad=R^w[i][j];
            for(int z=bad;z;z&=z-1)bad|=h[ix(z)];
            t[i][j]=t[j][i]=R&~bad;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int v=0;for(int z=N[i];z;z&=z-1)v|=t[ix(z)][j];
            f[i][j]=v;
        }
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int v=w[i][j];for(int z=N[j];z;z&=z-1)v|=f[i][ix(z)];
            if(v==R)return 1;
            ch|=v!=w[i][j];w[i][j]=w[j][i]=v;
        }
        if(!ch)return 0;
    }
}
using Callback=void(*)(const int*);
struct Search{
    A s{};int opts[64][64]{},m[6],p[6];vector<int>T;
    vector<array<int,64>> actions;long long leaves=0;Callback output;
    bool canon(int n){
        for(auto& u:actions){
            int a[6];for(int i=0;i<n;i++)a[i]=u[m[i]];
            sort(a,a+n);
            if(lexicographical_compare(a,a+n,m,m+n))return false;
        }
        return true;
    }
    void complete(A l,A h){
        for(int i=0;i<13;i++){
            int d=wt(l[i]);if(d>6)return;
            if(d==6)for(int z=h[i]^l[i];z;z&=z-1){
                int j=ix(z);h[j]&=~(1<<i);h[i]&=~(1<<j);
            }
        }
        if(two(l.data(),h.data(),13,8191))return;
        int u=-1,v=-1;
        if(p6(l.data(),13,p)){
            for(int i=0;i<6;i++)for(int j=i+2;j<6;j++)
                if(h[p[i]]&(1<<p[j])){u=p[i];v=p[j];}
            if(u<0)return;
        }else{
            for(int i=7;i<13&&u<0;i++)if(int f=h[i]^l[i]){u=i;v=ix(f);}
            if(u<0){leaves++;output(l.data());return;}
        }
        A present=l;edge(present,u,v);complete(present,h);
        h[u]&=~(1<<v);h[v]&=~(1<<u);complete(l,h);
    }
    void sets(int k,int st,A l,A h,int cov){
        if(k==6){if(cov)complete(l,h);return;}
        for(int ti=st;ti<(int)T.size();ti++){
            int t=T[ti];m[k]=t;if(!canon(k+1))continue;
            A a=l,b=h;int v=7+k;edge(a,6,v);edge(b,6,v);
            bool ok=true;
            for(int z=t;z;z&=z-1){
                int i=ix(z);if(wt(a[i])>=6){ok=false;break;}
                edge(a,i,v);edge(b,i,v);
            }
            if(!ok)continue;
            for(int j=0;j<k;j++){
                int o=opts[m[j]][t];if(!o){ok=false;break;}
                if(o&2)edge(b,j+7,v);
                if(o==2){
                    edge(a,j+7,v);if(wt(a[j+7])>6){ok=false;break;}
                }
            }
            if(!ok||wt(a[v])>6)continue;
            if(k>=2&&one(a,v+1,63))continue;
            sets(k+1,ti,a,b,cov|t);
        }
    }
    void run(){
        for(int t=0;t<64;t++)if(wt(t)<=5){
            A a=s;edge(a,6,7);for(int z=t;z;z&=z-1)edge(a,7,ix(z));
            if(!one(a,8,63)&&!p6(a.data(),8,p))T.push_back(t);
        }
        for(int t:T)for(int u:T)if(t<=u){
            A a=s;edge(a,6,7);edge(a,6,8);
            for(int z=t;z;z&=z-1)edge(a,7,ix(z));
            for(int z=u;z;z&=z-1)edge(a,8,ix(z));
            int o=0;
            for(int e=0;e<2;e++){
                if(e)edge(a,7,8);
                bool ok=true;for(int i=0;i<9;i++)ok&=wt(a[i])<=6;
                if(ok&&!p6(a.data(),9,p)&&!one(a,9,63))o|=1<<e;
            }
            opts[t][u]=opts[u][t]=o;
        }
        array<int,6> perm={0,1,2,3,4,5};
        do{
            array<int,64>a{};for(int t=1;t<64;t++)a[t]=a[t&(t-1)]|1<<perm[ix(t)];
            bool ok=true;for(int i=0;i<6;i++)ok&=a[s[i]]==s[perm[i]];
            if(ok)actions.push_back(a);
        }while(next_permutation(perm.begin(),perm.end()));
        sets(0,0,s,s,0);
    }
};
extern "C" long long enumerate6(const int* s,Callback cb){
    Search e;copy(s,s+6,e.s.begin());e.output=cb;e.run();return e.leaves;
}
'''
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(z|(((m>>i)&1)<<len(A)) for i,z in enumerate(A))+(m,)

def graph(A):
    G=nx.Graph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((i,j) for i,z in enumerate(A) for j in bits(z) if i<j)
    return G

def arr(A):
    return (c_int*len(A))(*A)

with TemporaryDirectory() as td:
    path=Path(td)/"e.cpp"; lib=Path(td)/"e.so"
    path.write_text(src)
    subprocess.run(["g++","-O3","-march=native","-shared","-fPIC","-std=c++17",str(path),"-o",str(lib)],check=True)
    F=CDLL(str(lib));ptr=POINTER(c_int);cb=CFUNCTYPE(None,ptr)
    F.enumerate6.argtypes=[ptr,cb];F.enumerate6.restype=c_longlong
    F.two.argtypes=[ptr,ptr,c_int,c_int];F.haspath.argtypes=[ptr,c_int]
    def path6(A):return bool(F.haspath(arr(A),len(A)))
    def win(A):
        a=arr(A)
        return bool(F.two(a,a,len(A),8191))
    found=[]
    callback=cb(lambda a: found.append(tuple(a[:13])))
    for S in [(34,5,10,20,40,17),(42,5,10,21,40,17),(50,5,10,52,9,9)]:
        n=F.enumerate6(arr(S),callback)
        print("S",S,"resistant leaves",n,flush=True)
    groups={}
    for A in set(found):
        G=graph(A)
        sig=tuple(sorted(dict(G.degree()).values()))
        bucket=groups.setdefault(sig,[])
        if not any(nx.is_isomorphic(G,H) for _,H in bucket):
            bucket.append((A,G))
    unique=sorted((A,G) for bucket in groups.values() for A,G in bucket)
    total=Counter()
    for A,G in unique:
        assert nx.is_connected(G) and not path6(A) and not win(A)
        base=add(A,0) # guard g=13, entrances start at 14
        # A P4 in R hit only at its first endpoint extends via g-x to P6.
        pats=set()
        for i in range(13):
            for j in bits(A[i]):
                for k in bits(A[j]&~(A[i]|1<<i)):
                    for u in bits(A[k]&~(A[j]|A[i]|1<<i|1<<j)):
                        pats.add((1<<i,1<<j|1<<k|1<<u))
        T=[]
        for t in range(1,8192):
            if t.bit_count()>8 or any(t&i and not t&q for i,q in pats):continue
            Z=add(base,t|8192)
            if not path6(Z) and not win(Z):T.append(t)
        if not T:continue
        P={}
        for i,j in combinations_with_replacement(range(len(T)),2):
            Z=add(base,T[i]|8192)
            o=0
            for e in (0,1):
                Q=add(Z,T[j]|8192|(e<<14))
                if not path6(Q) and not win(Q):o|=1<<e
            P[i,j]=P[j,i]=o
        def board(M):
            Z=base
            for k,t in enumerate(M):
                m=T[t]|8192
                for j,u in enumerate(M[:k]):
                    if P[t,u]==2:m|=1<<(14+j)
                Z=add(Z,m)
            return Z
        acts={tuple(T.index(sum(1<<p[i] for i in bits(t))) for t in T)
              for p in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()}
        wins=set();stats=Counter()
        for k in range(3,min(9,len(T))+1):
            for M in combinations(range(len(T)),k):
                support=frozenset(M)
                if any(H<=support for H in wins):continue
                if any(not P[i,j] for i,j in combinations(M,2)):continue
                if win(board(M)):wins.add(support)
        def search(M,start,deg,forced,supp):
            if len(M)==9:
                stats["after_filters_labelled"]+=1
                if any(tuple(sorted(a[t] for t in M))<M for a in acts):return
                stats["after_filters_orbits"]+=1
                Z=board(M)
                if win(Z):stats["whole_collection_win"]+=1;return
                print("NEEDS COMPLETIONS R",A,"entrance masks",tuple(T[t] for t in M),
                      "pair options",tuple(P[i,j] for i,j in combinations(M,2)),flush=True)
                return
            for t in range(start,len(T)):
                ns=supp|{t}
                if ns!=supp and any(H<=ns for H in wins):continue
                m=T[t]
                if any(deg[j]>=9 for j in bits(m)):continue
                op=tuple(P[t,j] for j in M)
                if 0 in op:continue
                nf=tuple(x+(o==2) for x,o in zip(forced,op))+(op.count(2),)
                V=M+(t,)
                if any(1+T[j].bit_count()+x>9 for j,x in zip(V,nf)):continue
                nd=deg.copy()
                for j in bits(m):nd[j]+=1
                search(V,t,nd,nf,ns)
        search((),0,[z.bit_count() for z in A],(),frozenset())
        raw=comb(len(T)+8,9)
        print("R",A,"type count",len(T),"Aut action size",len(acts),"raw",raw,
              "pair choices",dict(Counter(P[i,j] for i,j in combinations_with_replacement(range(len(T)),2))),
              "winning larger supports",len(wins),"nine-entrance results",dict(stats),flush=True)
        total.update(stats);total["attachable_iso_classes"]+=1;total["raw"]+=raw
    print("resistant R isomorphism classes",len(unique),"outer totals",dict(total))
```
