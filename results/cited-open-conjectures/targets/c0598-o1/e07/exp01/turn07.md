```python
from itertools import permutations
from pathlib import Path
import tempfile, subprocess, shutil

seeds = {
    0: (7,56,19,44,82,164),
    1: (7,56,19,100,26,164),
    4: (7,56,26,100,146,292),
    52: (7,56,19,44,82,37,26,100),
    67: (7,56,26,100,146,44,82,164),
}
data = [str(len(seeds))]
for h,s in seeds.items():
    rs = set()
    for a,b in ((range(3),range(3,6)),(range(3,6),range(3))):
        for p in permutations(a):
            for q in permutations(b):
                for w in permutations(range(6,10),max(s).bit_length()-6):
                    f = p+q+w
                    rs.add(tuple(sorted(sum(1<<j for i,j in enumerate(f) if x>>i&1)
                                        for x in s[2:])))
    data.append(" ".join(map(str,[h,len(s),*s,len(rs)])))
    data.extend(" ".join(map(str,r)) for r in sorted(rs))

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using B=__uint128_t;
using U=unsigned long long;
B bit(int i){return B(1)<<i;}
int ix(B b){return U(b)?__builtin_ctzll(U(b)):64+__builtin_ctzll(U(b>>64));}
int pc(B b){return __builtin_popcountll(U(b))+__builtin_popcountll(U(b>>64));}
B F,N[120],D[120];
int tr[120],id[1024],g[120][120];
unsigned char mp[120][120][120],invmp[120][120][120];
struct Pat{int p,a,b;};
vector<Pat> pats[1024];
vector<int> s;
map<int,vector<int>> seeds;
set<B> good;
vector<vector<int>> rings;
vector<vector<B>> witnesses;
int h;
long long nodes,leaves,emptyw;
bool timed;
chrono::steady_clock::time_point deadline;

void init(){
    int n=0;
    for(int x=0;x<1024;x++)if(__builtin_popcount(x)==3){tr[n]=x;id[x]=n++;}
    assert(n==120);F=bit(n)-1;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(tr[i]&tr[j])){
        D[i]|=bit(j);g[i][j]=1;
        int f[10],k=0;
        for(int subset:{tr[i],tr[j],1023^(tr[i]|tr[j])})
            for(int t=subset;t;t&=t-1)f[__builtin_ctz(t)]=k++;
        for(int x=0;x<n;x++){
            int y=0;
            for(int t=tr[x];t;t&=t-1)y|=1<<f[__builtin_ctz(t)];
            mp[i][j][x]=id[y];invmp[i][j][id[y]]=x;
        }
    }
    for(int i=0;i<n;i++)N[i]=D[i]|bit(i);
    for(int e=0;e<1024;e++)for(int p=0;p<32;p++){
        int A[6]={},z=0,a=-1,b=-1;
        for(int j=0;j<5;j++)for(int i=0;i<j;i++,z++)if(e>>z&1)A[i]|=1<<j,A[j]|=1<<i;
        for(int j=0;j<5;j++)if(p>>j&1)A[j]|=32,A[5]|=1<<j;
        int n1=0,n2=0;
        for(int i=0;i<6;i++){
            int d=__builtin_popcount(A[i]);
            if(d==1){n1++;if(a<0)a=i;else b=i;}
            n2+=d==2;
        }
        if(n1!=2||n2!=4)continue;
        if(A[a]&(1<<b)){pats[e].push_back({p,a,b});continue;}
        int reach=1;
        for(int z=0;z<5;z++)for(int i=0;i<6;i++)if(reach>>i&1)reach|=A[i];
        if(reach==63)pats[e].push_back({p,-1,-1});
    }
}
bool path(const int *A,int v,int allow,int dep){
    int c=A[v]&allow;
    if(dep==5)return c;
    for(;c;c&=c-1)if(path(A,__builtin_ctz(c),allow&~A[v],dep+1))return true;
    return false;
}
// For an initial seed plus a whole proposed witness, check every rooted hole.
bool valid(B U0){
    int vs[16],A[16]={},n=0;
    for(B z=U0;z;z&=z-1)vs[n++]=ix(z);
    assert(n<=14);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(g[vs[i]][vs[j]])
        A[i]|=1<<j,A[j]|=1<<i;
    int f=(1<<n)-1;
    for(int i=0;i<n;i++)if(path(A,i,f^(1<<i),1))return false;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(A[i]>>j&1){
        int R=f&~(A[i]|A[j]);
        for(int z=R;z;z=(z-1)&R){
            int m=__builtin_popcount(z);
            if(m<4||m>6)continue;
            int k=z;
            for(;k;k&=k-1)if(__builtin_popcount(A[__builtin_ctz(k)]&z)!=2)break;
            if(k)continue;
            int reach=z&-z,front=reach;
            while(front){
                int y=__builtin_ctz(front);front&=front-1;
                int add=A[y]&z&~reach;reach|=add;front|=add;
            }
            if(reach!=z)continue;
            B key=0;
            for(int t=z;t;t&=t-1)key|=bit(mp[vs[i]][vs[j]][vs[__builtin_ctz(t)]]);
            if(!good.count(key))return false;
        }
    }
    return true;
}
// Incremental hereditary constraints: P6 and every excluded rooted C4.
B add(B A,int v){
    int n=s.size();
    for(int l=3;l<n;l++)for(int k=2;k<l;k++)for(int j=1;j<k;j++){
        int b=s[j],c=s[k],d=s[l];
        int fixed=(g[b][c]<<2)|(g[b][d]<<4)|(g[c][d]<<5)|
                  (g[b][v]<<7)|(g[c][v]<<8)|(g[d][v]<<9);
        for(int i=0;i<j;i++){
            int a=s[i],e=fixed|g[a][b]|(g[a][c]<<1)|(g[a][d]<<3)|(g[a][v]<<6);
            for(Pat t:pats[e]){
                int p=t.p;
                B X=A&(p&1?D[a]:~D[a])&(p&2?D[b]:~D[b])&(p&4?D[c]:~D[c])
                     &(p&8?D[d]:~D[d])&(p&16?D[v]:~D[v]);
                X&=~(bit(a)|bit(b)|bit(c)|bit(d)|bit(v));
                if(t.a<0){A&=~X;continue;}
                int vv[6]={a,b,c,d,v,0};
                for(;X;X&=X-1){
                    int y=vv[5]=ix(X);B key=0;
                    auto f=mp[vv[t.a]][vv[t.b]];
                    for(int u=0;u<6;u++)if(u!=t.a&&u!=t.b)key|=bit(f[vv[u]]);
                    if(!good.count(key))A^=bit(y);
                }
            }
        }
    }
    return A;
}
B hood(B x){B y=x;for(;x;x&=x-1)y|=D[ix(x)];return y;}
bool chordal(B x){
    while(x){
        B z=x;
        for(;z;z&=z-1){
            int i=ix(z);B t=x&D[i],u=t;
            while(u && !(t&~N[ix(u)]))u&=u-1;
            if(!u){x^=bit(i);break;}
        }
        if(!z)return false;
    }
    return true;
}
void dfs(B S,B A){
    ++nodes;
    if((nodes&255)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    assert((S&A)==S);
    B best=0;int sz=121,n=s.size();
    auto clause=[&](B w){int k=pc(w);if(k<sz)sz=k,best=w;};
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        B R=A&~(N[s[i]]|N[s[j]]);
        if(pc(R)<4)return;
        for(int k=0;k<j;k++){
            B w=R&~N[s[k]];
            if(!w)return;
            if(!(w&S))clause(w);
        }
    }
    // Each original edge needs one entire compatible live ring. A set
    // hitting all unfinished rings gives a necessary positive clause.
    for(const auto &ws:witnesses){
        bool full=false,any=false;
        B hit=0,common=F;
        for(B w:ws)if(!(w&~A)){
            any=true;
            B t=w&~S;
            if(!t){full=true;break;}
            common&=t;
            if(!(hit&t))hit|=t&-t;
        }
        if(!any){emptyw++;return;}
        if(!full)clause(common?(common&-common):hit);
    }
    for(int i:s){
        B V=bit(i),P[5]={bit(i)};
        for(int d=1;d<=4;d++)V=hood(V)&A,P[d]=hood(P[d-1])&S;
        if(S&~V)return;
        B need=S&~P[4];
        if(need){
            B X[4];for(int d=0;d<4;d++)X[d]=hood(P[d])&(A^S);
            for(;need;need&=need-1){
                int j=ix(need);if(j>i)continue;
                B back=bit(j),w=0;
                for(int d=3;d>=0;d--){w|=back&X[d];if(d)back=hood(back)&A;}
                if(!w)return;
                clause(w);
            }
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
        B R=A&~(N[s[i]]|N[s[j]]);
        if(chordal(R))return;
        if(sz>1 && chordal(R&S)){
            B sub=R&S,w=0;
            for(B z=R&~S;z;z&=z-1){
                B v=z&-z;if(chordal(sub|v))sub|=v;else w|=v;
            }
            if(!w)return;
            clause(w);
        }
    }
    if(A==S){
        leaves++;
        if(leaves<=3){
            cout<<"game candidate "<<h<<":";
            for(int x:s)cout<<" "<<tr[x];
            cout<<endl;
        }
        return;
    }
    if(sz==121){
        best=(A^S)&-(A^S);dfs(S,A^best);if(timed)return;
    }
    for(;best;best&=best-1){
        int v=ix(best);B b=bit(v);
        B next=add(A,v);assert((next&S)==S&&(next&b));
        s.push_back(v);dfs(S|b,next);s.pop_back();if(timed)return;
        A^=b;
    }
}
int main(){
    init();int rows;cin>>rows;
    while(rows--){
        int key,k,nr;cin>>key>>k;
        for(int i=0;i<k;i++){int x;cin>>x;seeds[key].push_back(id[x]);}
        cin>>nr;
        while(nr--){
            B z=0;vector<int> r;
            for(int i=2;i<k;i++){int x;cin>>x;r.push_back(id[x]);z|=bit(id[x]);}
            assert(good.insert(z).second);rings.push_back(r);
        }
    }
    for(auto &entry:seeds){
        h=entry.first;
        B S=0,A=F;s.clear();witnesses.clear();
        for(int v:entry.second){assert(A&bit(v));A=add(A,v);S|=bit(v);s.push_back(v);}
        cout<<"seed "<<h<<" witness counts:";
        for(int i:s)for(int j:s)if(j<i&&g[i][j]){
            vector<B> ws;
            for(auto &r:rings){
                B w=0;for(int x:r)w|=bit(invmp[i][j][x]);
                if(!(w&~A)&&valid(S|w))ws.push_back(w);
            }
            cout<<" "<<ws.size();assert(!ws.empty());
            sort(ws.begin(),ws.end(),[&](B a,B b){return pc(a&~S)<pc(b&~S);});
            witnesses.push_back(ws);
        }
        cout<<endl;
        nodes=leaves=emptyw=0;timed=false;
        deadline=chrono::steady_clock::now()+chrono::seconds(46);
        dfs(S,A);
        cout<<"seed "<<h<<" complete "<<!timed<<" nodes "<<nodes
            <<" failed-witness nodes "<<emptyw<<" game candidates "<<leaves<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)/"search.cpp"
    p.write_text(cpp)
    exe=p.with_suffix("")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(data),text=True,check=True)
```
