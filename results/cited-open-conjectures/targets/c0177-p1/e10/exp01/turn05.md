```python
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def edge(u,v):
    return min(u,v),max(u,v)

def canonical(E, autos=False):
    n=1+max(max(e) for e in E)
    M=[[0]*n for _ in range(n)]
    for u,v in E:
        M[u][v]+=1
        if u!=v: M[v][u]+=1
    best,orders=None,[]
    def visit(P):
        nonlocal best,orders
        while True:
            Q=[]
            for B in P:
                if len(B)==1:
                    Q.append(B)
                    continue
                groups={}
                for u in B:
                    s=(M[u][u],*(sum(M[u][v] for v in A) for A in P))
                    groups.setdefault(s,[]).append(u)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q)==len(P): break
            P=Q
        split=[(len(b),i) for i,b in enumerate(P) if len(b)>1]
        if split:
            _,i=min(split)
            for u in P[i]:
                visit(P[:i]+[[u],[v for v in P[i] if v!=u]]+P[i+1:])
        else:
            p=tuple(b[0] for b in P)
            k=bytes(M[u][v] for i,u in enumerate(p) for v in p[i:])
            if best is None or k<best: best,orders=k,[p]
            elif autos and k==best: orders.append(p)
    visit([list(range(n))])
    return best,orders

def grow(cores):
    out={}
    for E in cores:
        n=1+max(max(e) for e in E)
        def put(drop,add):
            F=tuple(sorted([e for k,e in enumerate(E) if k not in drop]+[edge(*e) for e in add]))
            out.setdefault(canonical(F)[0],F)
        for i,(a,b) in enumerate(E):
            put((i,),[(a,n),(n,n+1),(n,n+1),(n+1,b)])
            put((i,),[(a,n),(n,b),(n,n+1),(n+1,n+1)])
            for j,(c,d) in enumerate(E[:i]):
                put((i,j),[(a,n),(b,n),(c,n+1),(d,n+1),(n,n+1)])
    return [out[k] for k in sorted(out)]

def subdivisions(E):
    n=1+max(max(e) for e in E)
    groups=sorted(set(E)); mult=Counter(E)
    _,O=canonical(E,True)
    move=set()
    for q in O:
        f=dict(zip(O[0],q))
        move.add(tuple(groups.index(edge(f[a],f[b])) for a,b in groups))
    opts=[[t for t in combinations_with_replacement(range(6),mult[a,b])
           if sum(t)<=5 and (a!=b or min(t)>=2) and t.count(0)<=1] for a,b in groups]
    seen=set()
    def visit(i,left,key):
        if i<len(groups):
            for t in opts[i]:
                if sum(t)<=left: yield from visit(i+1,left-sum(t),key+(t,))
        elif left==0 and key not in seen:
            seen.update(tuple(key[j] for j in p) for p in move)
            v=n; F=[]
            for (a,b),lengths in zip(groups,key):
                for l in lengths:
                    path=(a,*range(v,v+l),b); v+=l
                    F.extend(edge(x,y) for x,y in zip(path,path[1:]))
            yield tuple(sorted(F))
    yield from visit(0,5,())

pieces=[(5,tuple(sorted(edge(i,(i+1)%5) for i in range(5))))]
cores=[((0,1),)*3,((0,0),(0,1),(1,1))]
for n in (2,4,6,8):
    if n>2: cores=grow(cores)
    pieces.extend((n+5,F) for E in cores for F in subdivisions(E))
assert Counter(n for n,_ in pieces)=={5:1,7:6,9:52,11:536,13:6374}

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using W=uint64_t;
const int K=100000, rad[]={1,1,2,3}, pow10[]={1,10,100,1000,10000};
int stamp[K], score[K], orbit[K], cost[K];
vector<array<int,5>> perms;
vector<int> tr;
int digit(int c,bool C,bool D){return c==2?8+int(D):4*c+2*int(C)+int(D);}
int col(int a){return a/4;}
bool ok(int a,int b){
    return col(a)!=col(b) && ((a|b)&1)
        && (col(a)!=2 || (b&2)) && (col(b)!=2 || (a&2));
}
struct Graph{
    int n,m,d[16][16],deg[16]{},port[5],idx[16],order[16],colour[16]{};
    unsigned ban[16][4]{},near1[16]{},chosen[4]{};
    vector<int> states;
    void read(){
        cin>>n>>m;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)d[i][j]=i==j?0:100;
        for(int i=0;i<m;++i){
            int a,b;cin>>a>>b;assert(a!=b&&d[a][b]==100);
            d[a][b]=d[b][a]=1;++deg[a];++deg[b];
        }
        int k=0;
        for(int i=0;i<n;++i){
            idx[i]=-1;
            if(deg[i]==2){assert(k<5);port[k]=i;idx[i]=k++;}
            else assert(deg[i]==3);
        }
        assert(k==5);
        for(int h=0;h<n;++h)for(int i=0;i<n;++i)for(int j=0;j<n;++j)
            d[i][j]=min(d[i][j],d[i][h]+d[h][j]);
        for(int i=0;i<n;++i){
            for(int j=0;j<n;++j){
                assert(d[i][j]<100);
                for(int c=0;c<4;++c)if(d[i][j]<=rad[c])ban[i][c]|=1u<<j;
            }
            for(int j=0;j<5;++j)if(d[i][port[j]]<=1)near1[i]|=1u<<j;
        }
        unsigned used=0;
        for(int i=0;i<n;++i){
            int best=-1,score=-1;
            for(int j=0;j<n;++j)if(!(used>>j&1)){
                int s=10*__builtin_popcount(used&ban[j][0])+deg[j];
                if(s>score)score=s,best=j;
            }
            order[i]=best;used|=1u<<best;
        }
    }
    void dfs(int i,unsigned C,unsigned D,int id){
        if(i==n){
            int s=0;
            for(int j=0;j<5;++j)s+=pow10[j]*digit(colour[port[j]],(C>>j)&1,(D>>j)&1);
            if(stamp[s]!=id){stamp[s]=id;states.push_back(s);}
            return;
        }
        int v=order[i];
        for(int c=0;c<(idx[v]<0?4:3);++c)if(!(ban[v][c]&chosen[c])){
            colour[v]=c;chosen[c]|=1u<<v;
            dfs(i+1,c==2?C&~near1[v]:C,c==3?D&~near1[v]:D,id);
            chosen[c]^=1u<<v;
        }
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int N;cin>>N;int L=(N+63)/64;
    vector<vector<int>> left(N);vector<int> size(N);
    vector<W> a(size_t(K)*L),b(a.size());
    long long profiles=0;
    for(int id=0;id<N;++id){
        Graph g;g.read();g.dfs(0,31,31,id+1);size[id]=g.n;
        for(int s:g.states){
            a[size_t(s)*L+id/64]|=W(1)<<(id%64);
            // Exchange A and B globally. Retain one of the two left states;
            // both are still indexed on the right.
            int v=s;
            while(v && (v%10)>=8)v/=10;
            if((v%10)<4)left[id].push_back(s);
        }
        profiles+=g.states.size();
    }
    cout<<"D-free-port simultaneous profiles "<<profiles<<" pieces "<<N<<endl;
    // Boolean tensor transform: after digit j, processed digits index a
    // left requirement; remaining digits still index an actual right state.
    for(int j=0;j<5;++j){
        int stride=pow10[j];
        for(int base=0;base<K;base+=10*stride)for(int t=0;t<stride;++t)
            for(int x=0;x<10;++x){
                W*out=&b[size_t(base+t+x*stride)*L];fill(out,out+L,0);
                for(int y=0;y<10;++y)if(ok(x,y)){
                    const W*in=&a[size_t(base+t+y*stride)*L];
                    for(int h=0;h<L;++h)out[h]|=in[h];
                }
            }
        a.swap(b);
    }
    vector<W>().swap(b);
    array<int,5> p{0,1,2,3,4};
    do{perms.push_back(p);}while(next_permutation(p.begin(),p.end()));
    tr.resize(120*K);
    for(int s=0;s<K;++s){
        array<int,5> d;
        for(int i=0;i<5;++i)d[i]=s/pow10[i]%10;
        for(int k=0;k<120;++k){
            int q=0;for(int i=0;i<5;++i)q+=d[i]*pow10[perms[k][i]];
            tr[k*K+s]=q;
        }
        sort(d.begin(),d.end());int q=0;for(int i=0;i<5;++i)q+=d[i]*pow10[i];
        orbit[s]=q;
        for(int h=0;h<L;++h)score[s]+=__builtin_popcountll(a[size_t(s)*L+h]);
        cost[q]+=score[s];
    }
    int orbitn[K]{};for(int s=0;s<K;++s)++orbitn[orbit[s]];
    for(int s=0;s<K;++s)cost[s]=cost[s]*1LL*100/max(1,orbitn[s]);
    int start[14],end[14];
    for(int n:{5,7,9,11,13}){
        start[n]=lower_bound(size.begin(),size.end(),n)-size.begin();
        end[n]=upper_bound(size.begin(),size.end(),n)-size.begin();
    }
    for(int n:{5,7,9,11,13}){
        long long fail[14]{},examples=0,tries=0;
        vector<W> rem(L);vector<int> active(L);
        for(int id=start[n];id<end[n];++id){
            auto &states=left[id];
            sort(states.begin(),states.end(),[](int u,int v){
                int x=cost[orbit[u]],y=cost[orbit[v]];
                return x!=y?x>y:u<v;
            });
            for(int k=0;k<120;++k){
                int first=start[n]/64,A=0;
                for(int h=first;h<L;++h){rem[h]=~W(0);active[A++]=h;}
                rem[first]&=~W(0)<<(start[n]%64);
                if(N%64)rem[L-1]&=(W(1)<<(N%64))-1;
                for(int s:states){
                    int q=tr[k*K+s];const W*row=&a[size_t(q)*L];
                    ++tries;int j=0;
                    for(int i=0;i<A;++i){
                        int h=active[i];
                        if(rem[h]&=~row[h])active[j++]=h;
                    }
                    A=j;if(!A)break;
                }
                for(int i=0;i<A;++i){
                    int h=active[i];
                    for(W v=rem[h];v;v&=v-1){
                        int id2=64*h+__builtin_ctzll(v);++fail[size[id2]];
                        if(n!=5 && examples<3){
                            cout<<"needing a D port: pieces "<<id<<" "<<id2<<" permutation ";
                            for(int x:perms[k])cout<<x;
                            cout<<endl;++examples;
                        }
                    }
                }
            }
        }
        for(int m:{5,7,9,11,13})if(m>=n){
            long long all=120LL*(end[m]-start[m])*(end[n]-start[n]);
            cout<<n<<"+"<<m<<" labelled matchings "<<all
                <<" have D-free ports "<<all-fail[m]<<" no D-free-port witness "<<fail[m]<<endl;
        }
        cout<<"left order "<<n<<" bitset probes "<<tries<<endl;
    }
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"run.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(path/"run.cpp"),"-o",str(path/"run")],check=True)
    data=[str(len(pieces))]+[" ".join(map(str,[n,len(E),*(v for e in E for v in e)])) for n,E in pieces]
    subprocess.run([str(path/"run")],input="\n".join(data),text=True,check=True)
```
