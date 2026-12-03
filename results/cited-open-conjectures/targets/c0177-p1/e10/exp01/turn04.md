```python
# Each sandbox run starts fresh. Generate the pieces and test their joins
# in the same run; use no files or installed graph catalogues from prior turns.
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import tempfile, subprocess, shutil

def edge(u,v):
    return min(u,v),max(u,v)

def canonical(E, autos=False):
    n = 1+max(max(e) for e in E)
    M = [[0]*n for _ in range(n)]
    for u,v in E:
        M[u][v] += 1
        if u!=v: M[v][u] += 1
    best, orders = None, []
    def visit(P):
        nonlocal best,orders
        while True:
            Q = []
            for B in P:
                if len(B)==1:
                    Q.append(B)
                    continue
                groups = {}
                for u in B:
                    s = (M[u][u],*(sum(M[u][v] for v in A) for A in P))
                    groups.setdefault(s,[]).append(u)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q)==len(P): break
            P=Q
        split = [(len(b),i) for i,b in enumerate(P) if len(b)>1]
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
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using B=bitset<80>;
using W=uint64_t;
struct Cap{
    array<int,5> order;
    B match[5][64];
    bool allowed[32];
    int num=0;
};
vector<Cap> caps;
int norm(int w){return min(w,31^w);}
void init(){
    array<int,5> p{0,1,2,3,4};
    do{
        if(p[0] || p[1]>p[4])continue;
        Cap c{}; c.order=p;
        for(int s=0;s<32;++s){
            c.allowed[s]=true;
            for(int i=0;i<5;++i)
                if((s>>p[i]&1)&&(s>>p[(i+1)%5]&1))c.allowed[s]=false;
        }
        for(int w=0;w<1024;++w){
            int x[5],freq[4]{};
            for(int i=0;i<5;++i)++freq[x[i]=(w>>(2*i))&3];
            if(freq[2]>1||freq[3]>1)continue;
            bool ok=true;
            for(int i=0;i<5;++i)if(x[p[i]]==x[p[(i+1)%5]])ok=false;
            if(!ok)continue;
            int k=c.num++;assert(k<80);
            for(int i=0;i<5;++i){
                int C=2,D=3,v=p[i];
                for(int j=0;j<5;++j){
                    int h=abs(i-j);h=min(h,5-h);
                    if(x[p[j]]==2)C=min(C,h);
                    if(x[p[j]]==3)D=min(D,h);
                }
                for(int s=0;s<64;++s)
                    if((s&3)!=x[v] && ((s>>2)&3)+C>=2 && (s>>4)+D>=3)
                        c.match[v][s].set(k);
            }
        }
        assert(c.num==80);
        caps.push_back(c);
    }while(next_permutation(p.begin(),p.end()));
    assert(caps.size()==12);
}
struct Graph{
    int n,m,d[16][16],deg[16]{},port[5],idx[16],order[16];
    U ban[16][4]{},near1[16]{},near2[16]{},chosen[4]{};
    vector<pair<int,int>> E;
    unordered_set<U> exact;
    long long leaves=0;
    void read(){
        cin>>n>>m;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)d[i][j]=i==j?0:100;
        for(int i=0;i<m;++i){
            int a,b;cin>>a>>b;assert(a!=b&&d[a][b]==100);
            E.emplace_back(a,b);d[a][b]=d[b][a]=1;++deg[a];++deg[b];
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
        int r[4]={1,1,2,3};
        for(int i=0;i<n;++i){
            for(int j=0;j<n;++j){
                assert(d[i][j]<100);
                for(int c=0;c<4;++c)if(d[i][j]<=r[c])ban[i][c]|=1u<<j;
            }
            for(int j=0;j<5;++j){
                if(d[i][port[j]]<=1)near1[i]|=1u<<j;
                if(d[i][port[j]]<=2)near2[i]|=1u<<j;
            }
        }
        U used=0;
        for(int i=0;i<n;++i){
            int best=-1,score=-1;
            for(int j=0;j<n;++j)if(!(used>>j&1)){
                int s=10*__builtin_popcount(used&ban[j][0])+deg[j];
                if(s>score)score=s,best=j;
            }
            order[i]=best;used|=1u<<best;
        }
    }
    void dfs(int i,U w,U c2,U d2,U d3){
        if(i==n){++leaves;exact.insert(w|(c2<<10)|(d2<<15)|(d3<<20));return;}
        int v=order[i];
        for(int c=0;c<4;++c)if(!(ban[v][c]&chosen[c])){
            chosen[c]|=1u<<v;
            dfs(i+1,idx[v]<0?w:w|(U(c)<<(2*idx[v])),
                c==2?c2&~near1[v]:c2,c==3?d2&~near1[v]:d2,c==3?d3&~near2[v]:d3);
            chosen[c]^=1u<<v;
        }
    }
};
using Key=vector<int>;
map<int,vector<Key>> low;
map<int,long long> leaves,profiles;
map<int,map<int,int>> caphist;
map<int,int> emptyLow;
void process(Graph &g,int id){
    g.dfs(0,0,31,31,31);
    leaves[g.n]+=g.leaves; profiles[g.n]+=g.exact.size();
    B covered[12];
    U options[16]{};
    for(U z:g.exact){
        int w=z&1023,c2=(z>>10)&31,d2=(z>>15)&31,d3=(z>>20)&31;
        int dm=0,bs=0,s[5];
        for(int i=0;i<5;++i){
            int k=(w>>(2*i))&3;
            if(k==3)dm|=1<<i;
            if(k==1)bs|=1<<i;
            int C=k==2?0:1+((c2>>i)&1);
            int D=k==3?0:1+((d2>>i)&1)+((d3>>i)&1);
            s[i]=k|(C<<2)|(D<<4);
        }
        if(!(w&682))options[norm(bs)]|=1u<<d2;
        for(int j=0;j<12;++j)if(caps[j].allowed[dm]){
            auto &a=caps[j].match;
            covered[j]|=a[0][s[0]]&a[1][s[1]]&a[2][s[2]]&a[3][s[3]]&a[4][s[4]];
        }
    }
    Key key;
    for(int w=0;w<16;++w)for(int q=0;q<32;++q)if(options[w]>>q&1){
        bool maximal=true;
        for(int h=q+1;h<32;++h)if((options[w]>>h&1)&&(h&q)==q){maximal=false;break;}
        if(maximal)key.push_back(32*w+q);
    }
    emptyLow[g.n]+=key.empty();
    low[g.n].push_back(key);
    for(int j=0;j<12;++j){
        int cnt=covered[j].count();caphist[g.n][cnt]++;
        if(!cnt && g.n!=5){
            cout<<"CAP CANDIDATE order "<<g.n<<" id "<<id<<" right edges";
            for(auto [a,b]:g.E)cout<<" "<<a<<"-"<<b;
            cout<<" cap in cyclic order, listed by attached right vertex";
            for(int a:caps[j].order)cout<<" "<<g.port[a];
            cout<<endl;exit(0);
        }
    }
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);init();
    int N;cin>>N;
    for(int i=0;i<N;++i){
        Graph g;g.read();process(g,i);
    }
    for(auto &[n,H]:caphist){
        cout<<"order "<<n<<" pieces "<<low[n].size()<<" interior_colourings "<<leaves[n]
            <<" simultaneous_profiles "<<profiles[n]<<" pieces_without_all_low_ports "<<emptyLow[n]
            <<" cap_extensions(min,max) "<<H.begin()->first<<","<<H.rbegin()->first
            <<" min_attained_layouts_mod_cap_symmetry "<<H.begin()->second<<endl;
    }
    assert(caphist[5][0]==1);
    // Exact restricted join: all ten ports low. Opposite low words suffice
    // up to swapping A/B; D-clearance >=2 must cover every join on one end.
    vector<array<int,32>> moves;
    array<int,5> p{0,1,2,3,4};
    do{
        array<int,32> f{};
        for(int h=0;h<32;++h)for(int i=0;i<5;++i)if(h>>i&1)f[h]|=1<<p[i];
        moves.push_back(f);
    }while(next_permutation(p.begin(),p.end()));
    for(auto &[n,A]:low)if(n>5){
        map<Key,int> types;
        for(auto &k:A)for(auto &f:moves){
            Key t;
            for(int v:k)t.push_back(norm(f[v/32])*32+(31^f[v%32]));
            sort(t.begin(),t.end());++types[t];
        }
        cout<<"left order "<<n<<" distinct permuted low requirements "<<types.size()<<endl;
        for(auto &[m,Bs]:low)if(m>=n){
            int L=(Bs.size()+63)/64;
            vector<vector<W>> right(512,vector<W>(L));
            for(int j=0;j<(int)Bs.size();++j)for(int v:Bs[j]){
                int mask=v%32;
                for(int h=mask;;h=(h-1)&mask){
                    right[v/32*32+h][j/64]|=W(1)<<(j%64);
                    if(!h)break;
                }
            }
            long long good=0;
            vector<W> hit(L);
            for(auto &[t,mult]:types){
                fill(hit.begin(),hit.end(),0);
                for(int v:t)for(int i=0;i<L;++i)hit[i]|=right[v][i];
                long long count=0;for(W v:hit)count+=__builtin_popcountll(v);
                good+=mult*count;
            }
            long long all=120LL*A.size()*Bs.size();
            cout<<"both sides nonpentagons "<<n<<"+"<<m<<" ordered-within-layer layouts "
                <<all<<" all-low SAT "<<good<<" need a high port "<<all-good<<endl;
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/"run.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3",str(path/"run.cpp"),"-o",str(path/"run")],check=True)
    data=[str(len(pieces))]+[" ".join(map(str,[n,len(E),*(v for e in E for v in e)])) for n,E in pieces]
    subprocess.run([str(path/"run")],input="\n".join(data),text=True,check=True)
```
