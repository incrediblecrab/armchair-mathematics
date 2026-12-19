```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using M=__uint128_t;
using V=vector<int>;
using DP=array<M,26>;
const int pw[]={1,3,9,27,81};
int plusv[81][81],negv[81],third[81][81],dotv[81][40],par[81],axisv[81];
M wrap[4][3];
U orth[81],salt[82];
M bit(int i){return M(1)<<i;}
int pc(M m){return __builtin_popcountll(U(m))+__builtin_popcountll(U(m>>64));}
U mix(U x){
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
void init(){
    for(int i=0;i<82;i++)salt[i]=mix(i+0x9e3779b97f4a7c15ULL);
    for(int x=0;x<81;x++)for(int y=0;y<81;y++){
        for(int p:{1,3,9,27})plusv[x][y]+=p*((x/p%3+y/p%3)%3);
    }
    for(int x=0;x<81;x++){
        negv[x]=plusv[x][x];
        for(int d=0;d<4;d++){
            int t=x/pw[d]%3;wrap[d][t]|=bit(x);
            if(t){par[x]=x-pw[d];axisv[x]=d;}
        }
    }
    int j=0;
    for(int u=1;u<81;u++)if(u<negv[u]){
        for(int x=0;x<81;x++){
            int z=0;for(int p:{1,3,9,27})z+=(x/p%3)*(u/p%3);
            dotv[x][j]=z%3;
            if(z%3==0)orth[x]|=U(1)<<j;
        }
        j++;
    }
    assert(j==40);
    for(int x=0;x<81;x++)for(int y=0;y<81;y++)third[x][y]=negv[plusv[x][y]];
}
M shift(M m,int x){
    for(int d=0;x;x/=3,d++){
        int p=pw[d];
        if(x%3==1)m=((m&~wrap[d][2])<<p)|((m&wrap[d][2])>>(2*p));
        if(x%3==2)m=((m&~wrap[d][0])>>p)|((m&wrap[d][0])<<(2*p));
    }
    return m;
}
void append(DP& dp,int n,int x){
    for(int j=n+1;j;j--)dp[j]|=shift(dp[j-1],x);
}
struct Cap{
    V s;
    M mask=0;
    array<U,81> col{};
    U key=0;
    Cap(V v):s(move(v)){
        int h[40][3]{};
        for(int x:s){mask|=bit(x);for(int j=0;j<40;j++)h[j][dotv[x][j]]++;}
        for(int x:s){
            for(int j=0;j<40;j++)col[x]+=salt[h[j][dotv[x][j]]];
            key+=mix(col[x]);
        }
    }
};
bool iso(const Cap& a,const Cap& b,int d){
    int f[]={0,1,3,9,27},o=0,delta[4]{};
    array<V,5> opt;
    for(int i=0;i<=d;i++){
        for(int y:b.s)if(a.col[f[i]]==b.col[y])opt[i].push_back(y);
        if(opt[i].empty())return false;
    }
    auto rec=[&](auto&& self,int i,U ker)->bool{
        if(i>d){
            int im[81];im[0]=o;
            for(int x=1;x<pw[d];x++)im[x]=plusv[im[par[x]]][delta[axisv[x]]];
            for(int x:a.s)if(!(bit(im[x])&b.mask))return false;
            return true;
        }
        for(int y:opt[i]){
            U k=ker;
            if(i){
                int z=plusv[y][negv[o]];delta[i-1]=z;k&=orth[z];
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
    for(int n=d+1;;n++){
        unordered_map<U,V> bins;vector<Cap> next;
        for(auto& c:all[n]){
            M no=c.mask;
            for(int x:c.s)for(int y:c.s)no|=bit(third[x][y]);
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
struct Profile{array<int,13> card{};unsigned zero=0;};
vector<Profile> outer[13];
bool weaker(const Profile& p,const Profile& q,int n){
    if(p.zero&~q.zero)return false;
    for(int j=0;j<=n;j++)if(p.card[j]>q.card[j])return false;
    return true;
}
void gen_outer(const V& s,int pos,int n,const DP& dp){
    Profile p;
    for(int j=0;j<=n;j++){
        p.card[j]=pc(dp[j]);
        if(j%3==0 && (dp[j]&1))p.zero|=1u<<j;
    }
    auto& v=outer[n];
    if(none_of(v.begin(),v.end(),[&](const Profile& q){return weaker(q,p,n);})){
        v.erase(remove_if(v.begin(),v.end(),[&](const Profile& q){return weaker(p,q,n);}),v.end());
        v.push_back(p);
    }
    if(n==12)return;
    for(int i=pos;i<(int)s.size();i++){
        DP q=dp;append(q,n,s[i]);gen_outer(s,i+1,n+1,q);
    }
}
struct Rule{
    array<int,16> need;unsigned zero=0;
    Rule(){need.fill(82);}
};
bool harder(const Rule& p,const Rule& q){
    if(p.zero&~q.zero)return false;
    for(int i=0;i<16;i++)if(p.need[i]<q.need[i])return false;
    return true;
}
vector<Rule> rules(int a,int b,int c,int two){
    vector<Rule> r;
    for(auto& B:outer[b])for(auto& C:outer[c]){
        Rule p;
        for(int t:{12,15})if(two || t==15){
            for(int j=0;j<=b;j++)for(int l=0;l<=c;l++){
                int i=t-j-l;
                if(i<0 || i>a || (j-l)%3)continue;
                int bc=max(B.card[j],C.card[l]);
                if(B.card[j]+C.card[l]>81)bc=81;
                p.need[i]=min(p.need[i],82-bc);
                if(((B.zero>>j)&(C.zero>>l)&1u)!=0)p.zero|=1u<<i;
            }
        }
        if(any_of(r.begin(),r.end(),[&](const Rule& q){return harder(q,p);}))continue;
        r.erase(remove_if(r.begin(),r.end(),[&](const Rule& q){return harder(p,q);}),r.end());
        r.push_back(p);
    }
    return r;
}
bool covered(int n,const DP& dp,const vector<Rule>& r){
    int sizes[16]{};unsigned zeros=0;
    for(int i=0;i<=min(n,15);i++){sizes[i]=pc(dp[i]);if(dp[i]&1)zeros|=1u<<i;}
    for(auto& p:r){
        if(p.zero&zeros)continue;
        bool hit=false;
        for(int i=0;i<=min(n,15);i++)if(sizes[i]>=p.need[i]){hit=true;break;}
        if(!hit)return false;
    }
    return true;
}
long long ch[22][22];
struct Scan{
    int a;
    vector<Rule> r;
    long long pass=0,fail=0,by[22]{};
    V example;
    void go(const V& s,int pos,int n,unsigned dup,const DP& dp){
        if(covered(n,dp,r)){pass+=ch[s.size()-pos][a-n];return;}
        if(n==a){
            fail++;by[s.size()]++;
            if(example.empty()){
                example=s;
                for(int h=0;h<(int)s.size();h++)if(dup>>h&1)example.push_back(s[h]);
            }
            return;
        }
        for(int i=pos;i<=(int)s.size()-(a-n);i++){
            DP q=dp;append(q,n,s[i]);go(s,i+1,n+1,dup|(1u<<i),q);
        }
    }
};
int main(){
    init();
    for(int n=0;n<22;n++){
        ch[n][0]=ch[n][n]=1;
        for(int j=1;j<n;j++)ch[n][j]=ch[n-1][j-1]+ch[n-1][j];
    }
    DP empty{};empty[0]=1;gen_outer({},0,0,empty);
    vector<V> four;
    vector<DP> roots;
    for(int d=0;d<=4;d++){
        auto caps=census(d);
        if(d==4){assert(caps.size()==21);assert(caps[10].size()==267);}
        for(auto& level:caps)for(auto& c:level){
            DP dp=empty;int n=0;
            for(int x:c.s)append(dp,n++,x);
            if(n<=12)gen_outer(c.s,0,n,dp);
            if(d==4){four.push_back(c.s);roots.push_back(dp);}
        }
    }
    cout<<"rank-four cap orbits "<<four.size()<<"; Pareto outer signatures:";
    for(auto& v:outer)cout<<" "<<v.size();
    cout<<endl;
    using P=array<int,3>;
    set<array<int,4>> cases;
    for(P p:vector<P>{{23,2,0},{22,3,0},{21,3,1},{20,4,1},{19,4,2},{18,7,0},
                       {18,5,2},{17,8,0},{16,8,1},{15,9,1},{13,12,0}}){
        cases.insert({p[0],p[1],p[2],0});
        for(P q:vector<P>{{3,0,0},{0,3,0},{0,0,3},{1,1,1}}){
            P v=p;for(int i=0;i<3;i++)v[i]-=q[i];
            sort(v.rbegin(),v.rend());
            if(v[2]>=0)cases.insert({v[0],v[1],v[2],1});
        }
    }
    assert(cases.size()==32);
    for(auto [a,b,c,two]:cases){
        Scan s;s.a=a;s.r=rules(a,b,c,two);
        long long total=0;
        for(int id=0;id<(int)four.size();id++){
            const V& v=four[id];int n=v.size();
            if(n>a || 2*n<a)continue;
            total+=ch[n][a-n];s.go(v,0,n,0,roots[id]);
        }
        assert(total==s.pass+s.fail);
        cout<<a<<","<<b<<","<<c<<" T="<<(two?"12|15":"15")<<" rules="<<s.r.size()
            <<" A_templates="<<total<<" unresolved="<<s.fail;
        for(int n=5;n<=20;n++)if(s.by[n])cout<<" "<<n<<":"<<s.by[n];
        if(s.fail){cout<<" exampleA=";for(int x:s.example)cout<<x<<".";}
        cout<<endl;
    }
}
'''
with TemporaryDirectory(prefix="egz25_") as tmp:
    root = Path(tmp)
    (root / "search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc, "-O3", "-std=c++17", "search.cpp", "-o", "search"],
                   cwd=root, check=True, timeout=40)
    subprocess.run(["./search"], cwd=root, check=True, timeout=245)
```
