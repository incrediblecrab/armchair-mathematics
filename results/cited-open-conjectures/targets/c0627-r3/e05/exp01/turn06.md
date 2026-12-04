```python
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, shutil, subprocess, zlib
from collections import Counter

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t; using M=__uint128_t; using V=vector<int>;
using D=array<M,24>;
int pw[]={1,3,9,27,81},addv[81][81],negv[81],ax[81],pa[81],dotv[81][40];
M wrap[4][3],fiber[40][3];
U orth[81],salt[82];
M bit(int i){return M(1)<<i;}
int pc(M v){return __builtin_popcountll(U(v))+__builtin_popcountll(U(v>>64));}
U mix(U x){
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
void init(){
    for(int i=0;i<82;i++)salt[i]=mix(i+0x9e3779b97f4a7c15ULL);
    for(int x=0;x<81;x++)for(int y=0;y<81;y++)
        for(int p:{1,3,9,27})addv[x][y]+=p*((x/p%3+y/p%3)%3);
    for(int x=0;x<81;x++){
        negv[x]=addv[x][x];
        for(int d=0;d<4;d++){
            int t=x/pw[d]%3;wrap[d][t]|=bit(x);
            if(t){ax[x]=d;pa[x]=x-pw[d];}
        }
    }
    int j=0;for(int u=1;u<81;u++)if(u<negv[u]){
        for(int x=0;x<81;x++){
            int t=0;for(int p:{1,3,9,27})t+=(u/p%3)*(x/p%3);
            dotv[x][j]=t%3;fiber[j][t%3]|=bit(x);
            if(t%3==0)orth[x]|=U(1)<<j;
        }
        j++;
    }
    assert(j==40);
}
M shift(M m,int x){
    for(int d=0;x;x/=3,d++){
        int p=pw[d];
        if(x%3==1)m=((m&~wrap[d][2])<<p)|((m&wrap[d][2])>>(2*p));
        if(x%3==2)m=((m&~wrap[d][0])>>p)|((m&wrap[d][0])<<(2*p));
    }
    return m;
}
void append(D& dp,int n,int x){
    for(int j=n+1;j;j--)dp[j]|=shift(dp[j-1],x);
}
struct Cap{
    V s; M mask=0; array<U,81> col{}; U key=0;
    Cap(V v):s(move(v)){
        int h[40][3]{};
        for(int x:s){mask|=bit(x);for(int j=0;j<40;j++)h[j][dotv[x][j]]++;}
        for(int x:s){for(int j=0;j<40;j++)col[x]+=salt[h[j][dotv[x][j]]];key+=mix(col[x]);}
    }
};
bool iso(const Cap& a,const Cap& b,int d){
    int f[]={0,1,3,9,27},o=0,dl[4]{}; array<V,5> opt;
    for(int i=0;i<=d;i++){
        for(int y:b.s)if(a.col[f[i]]==b.col[y])opt[i].push_back(y);
        if(opt[i].empty())return false;
    }
    auto rec=[&](auto&& self,int i,U ker)->bool{
        if(i>d){
            int im[81];im[0]=o;
            for(int x=1;x<pw[d];x++)im[x]=addv[im[pa[x]]][dl[ax[x]]];
            for(int x:a.s)if(!(bit(im[x])&b.mask))return false;
            return true;
        }
        for(int y:opt[i]){
            U k=ker;
            if(i){int z=addv[y][negv[o]];dl[i-1]=z;k&=orth[z];
                if(__builtin_popcountll(k)!=(pw[4-i]-1)/2)continue;
            }else o=y;
            if(self(self,i+1,k))return true;
        }
        return false;
    };
    return rec(rec,0,(U(1)<<40)-1);
}
vector<vector<Cap>> census(int d){
    V f{0};for(int i=0;i<d;i++)f.push_back(pw[i]);
    vector<vector<Cap>> all(d+2);all.back().emplace_back(f);
    for(int n=d+1;n<12;n++){
        vector<Cap> next;unordered_map<U,V> bins;
        for(auto& c:all[n]){
            M no=c.mask;
            for(int x:c.s)for(int y:c.s)no|=bit(negv[addv[x][y]]);
            for(int x=0;x<pw[d];x++)if(!(no&bit(x))){
                V v=c.s;v.push_back(x);Cap child(move(v));
                V& bin=bins[child.key];bool old=false;
                for(int id:bin)if(iso(child,next[id],d)){old=true;break;}
                if(!old){bin.push_back(next.size());next.push_back(move(child));}
            }
        }
        if(next.empty())break;
        all.push_back(move(next));
    }
    return all;
}
struct P{array<int,13> card{};unsigned zero=0;};
vector<P> outer[13];
bool weaker(const P& p,const P& q,int n){
    if(p.zero&~q.zero)return false;
    for(int i=0;i<=n;i++)if(p.card[i]>q.card[i])return false;
    return true;
}
void outergen(const V& s,int pos,int n,const D& dp){
    P p;for(int j=0;j<=n;j++){
        p.card[j]=pc(dp[j]);if(j%3==0 && (dp[j]&1))p.zero|=1u<<j;
    }
    auto& v=outer[n];
    if(none_of(v.begin(),v.end(),[&](const P& q){return weaker(q,p,n);})){
        v.erase(remove_if(v.begin(),v.end(),[&](const P& q){return weaker(p,q,n);}),v.end());
        v.push_back(p);
    }
    if(n<12)for(int i=pos;i<(int)s.size();i++){
        D t=dp;append(t,n,s[i]);outergen(s,i+1,n+1,t);
    }
}
using Sig=array<int,16>;
vector<Sig> scalar(int n){
    vector<Sig> v;
    for(int x=0;x<=n;x++)for(int y=0;x+y<=n;y++){
        Sig s{};for(int i=0;i<=x;i++)for(int j=0;j<=y;j++)for(int k=0;k<=n-x-y;k++)
            s[i+j+k]|=1<<((j+2*k)%3);
        v.push_back(s);
    }
    return v;
}
struct Scan{
    int a,b,c,two,id,first=0,last=0;
    vector<Sig> scalarRules;
    vector<array<int,3>> splits;
    Scan(int A,int B,int C,int T,int I):a(A),b(B),c(C),two(T),id(I){
        for(int t:{12,15})if(two || t==15)
            for(int j=0;j<=b;j++)for(int k=0;k<=c;k++){
                int i=t-j-k;
                if(i>=0 && i<=a && (j-k)%3==0)splits.push_back({i,j,k});
            }
        for(auto& v:scalar(b))for(auto& w:scalar(c)){
            Sig s{};
            for(auto [i,j,k]:splits)for(int x=0;x<3;x++)for(int y=0;y<3;y++)
                if((v[j]>>x&1)&&(w[k]>>y&1))s[i]|=1<<((6-x-y)%3);
            scalarRules.push_back(s);
        }
        sort(scalarRules.begin(),scalarRules.end());
        scalarRules.erase(unique(scalarRules.begin(),scalarRules.end()),scalarRules.end());
    }
    bool cardprune(const D& dp){
        int size[16];for(int i=0;i<=15;i++)size[i]=pc(dp[i]);
        for(auto& v:outer[b])for(auto& w:outer[c]){
            bool hit=false;
            for(auto [i,j,k]:splits){
                if((dp[i]&1)&&(v.zero>>j&1)&&(w.zero>>k&1)){hit=true;break;}
                int bc=max(v.card[j],w.card[k]);
                if(v.card[j]+w.card[k]>81)bc=81;
                if(size[i]+bc>81){hit=true;break;}
            }
            if(!hit)return false;
        }
        return true;
    }
    bool scalarprune(const D& dp){
        for(int d=0;d<40;d++){
            Sig full{};
            for(int i=0;i<=min(15,a);i++)for(int r=0;r<3;r++)
                if(!(fiber[d][r]&~dp[i]))full[i]|=1<<r;
            bool some=false;
            for(auto& s:scalarRules){
                bool hit=false;for(int i=0;i<16;i++)if(full[i]&s[i]){hit=true;break;}
                if(!hit){some=true;break;}
            }
            if(!some)return true;
        }
        return false;
    }
    void go(const V& s,int pos,int n,int dup,const D& dp){
        if(cardprune(dp))return;
        if(n==a){
            first++;
            if(scalarprune(dp))return;
            last++;
            cout<<"L "<<id;
            for(int i=0;i<(int)s.size();i++){
                cout<<" "<<s[i];if(dup>>i&1)cout<<" "<<s[i];
            }
            cout<<"\n";
            return;
        }
        for(int i=pos;i<=(int)s.size()-(a-n);i++){
            D t=dp;append(t,n,s[i]);go(s,i+1,n+1,dup|(1<<i),t);
        }
    }
};
int main(){
    init();D empty{};empty[0]=1;outergen({},0,0,empty);
    vector<V> four;
    for(int d=0;d<=4;d++){
        auto caps=census(d);
        for(auto& level:caps)for(auto& c:level){
            D dp=empty;int n=0;for(int x:c.s)append(dp,n++,x);
            outergen(c.s,0,n,dp);
            if(d==4 && n<=10)four.push_back(c.s);
        }
    }
    int a,b,c,two,lo,hi,expected,id=0;
    while(cin>>a>>b>>c>>two>>lo>>hi>>expected){
        Scan s(a,b,c,two,id);
        for(auto& v:four)if(lo<=(int)v.size()&&(int)v.size()<=hi && 2*(int)v.size()>=a){
            D dp=empty;int n=0;for(int x:v)append(dp,n++,x);
            s.go(v,0,n,0,dp);
        }
        assert(s.first==expected);
        cout<<"S "<<id++<<" "<<a<<" "<<b<<" "<<c<<" "<<two<<" "<<s.first<<" "<<s.last<<"\n";
    }
}
'''
cases = """13 8 1 1 7 10 319
13 9 0 1 7 10 319
13 12 0 0 7 9 20
14 8 0 1 8 10 185
16 8 1 0 9 10 108
17 8 0 0 9 10 39
18 5 2 0 10 10 9
18 7 0 0 10 10 9
19 4 2 0 10 10 1
"""
with TemporaryDirectory() as tmp:
    root = Path(tmp)
    (root/"scan.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    "scan.cpp","-o","scan"],cwd=root,check=True,timeout=40)
    res=subprocess.run(["./scan"],cwd=root,input=cases,text=True,capture_output=True,timeout=235)
    if res.returncode:
        raise RuntimeError(res.stderr + res.stdout[-1500:])
records=[]
for line in res.stdout.splitlines():
    if line.startswith("S "):
        print("id,a,b,c,one triple removed,prior unresolved,after scalar fibres:",line[2:])
    else:
        tag, *nums = line.split()
        assert tag=="L"
        ident,*layer=map(int,nums)
        records.append(bytes([ident,len(layer),*sorted(layer)]))
blob=base64.b85encode(zlib.compress(b"".join(records),9)).decode()
print("remaining records by ID:",sorted(Counter(x[0] for x in records).items()))
print("packed survivor bytes (base85/zlib; records ID,length,points):",len(blob))
if len(blob)<12000:
    print(blob)
```
