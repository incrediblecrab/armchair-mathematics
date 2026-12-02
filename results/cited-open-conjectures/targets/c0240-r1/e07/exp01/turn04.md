```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Independent coverage audit: original labelled pair equations, no quotient
# by units/Galois orbits. Identify the actual cyclic group of each isolated
# survivor, and distinguish positive-dimensional survivors if there are any.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using Z=int64_t;
using V=array<Z,4>;
using A=array<Z,5>;
using U=uint64_t;
using Key=pair<int,vector<int>>;
int pop(U x){return __builtin_popcountll(x);}
Z rem(Z x,Z q){return (x%q+q)%q;}
struct F{int p;Z q;array<A,8>d;vector<A> guard;};
struct H{
    V v;Z num,den;
    bool operator<(const H&h)const{return tie(v,den,num)<tie(h.v,h.den,h.num);}
};
struct Eq{int i,j,k,l,id;};
vector<Eq> eq;
map<H,int> planes(const F&f){
    map<H,int> out;
    for(auto e:eq){
        V a{};Z g=0;int sign=0;
        for(int t=0;t<f.p;t++){
            a[t]=f.d[e.i][t]+f.d[e.j][t]-f.d[e.k][t]-f.d[e.l][t];
            if(a[t]&&!sign)sign=a[t]>0?1:-1;
            g=gcd(g,a[t]);
        }
        if(!g)continue;
        Z b=rem(sign*(f.d[e.k][4]+f.d[e.l][4]-f.d[e.i][4]-f.d[e.j][4]),f.q);
        for(Z &x:a)x=x/g*sign;
        for(Z u=0;u<g;u++){
            Z n=b+u*f.q,q=g*f.q,z=gcd(n,q);
            H h{a,n/z,q/z};
            auto [it,ok]=out.emplace(h,e.id);
            if(!ok)it->second=min(it->second,e.id);
        }
    }
    return out;
}
Z bez(Z a,Z b,Z&x,Z&y){
    if(!b){x=a<0?-1:1;y=0;return abs(a);}
    Z u,v,g=bez(b,a%b,u,v);x=v;y=u-(a/b)*v;return g;
}
F restrict_to(const F&f,const H&h){
    V v=h.v;array<V,4> M{};
    for(int i=0;i<f.p;i++)M[i][i]=1;
    for(int j=1;j<f.p;j++)if(v[j]){
        Z s,t,g=bez(v[0],v[j],s,t);
        for(int i=0;i<f.p;i++){
            Z a=M[i][0],b=M[i][j];
            M[i][0]=s*a+t*b;M[i][j]=(v[0]*b-v[j]*a)/g;
        }
        v[0]=g;v[j]=0;
    }
    if(v[0]!=1)abort();
    F z{};z.p=f.p-1;z.q=lcm(h.den,f.q);
    auto transform=[&](A a){
        V w{};for(int i=0;i<f.p;i++)for(int j=0;j<f.p;j++)w[j]+=a[i]*M[i][j];
        A b{};for(int j=1;j<f.p;j++)b[j-1]=w[j];
        b[4]=rem(a[4]*(z.q/f.q)+h.num*w[0]*(z.q/h.den),z.q);
        return b;
    };
    for(int i=0;i<8;i++)z.d[i]=transform(f.d[i]);
    for(auto a:f.guard)z.guard.push_back(transform(a));
    return z;
}
unordered_map<string,pair<int,int>> scan_cache;
pair<int,int> pool(const F&f){
    // After translating a point of X to zero, its incident hosts are among
    // H_i=D-d_i. Actual point subsets are uint64_t masks on D-D.
    string sig;
    map<A,int> ids;
    int pos[8][8];
    for(int i=0;i<8;i++)for(int j=0;j<8;j++){
        A a{};for(int t=0;t<f.p;t++)a[t]=f.d[j][t]-f.d[i][t];
        a[4]=rem(f.d[j][4]-f.d[i][4],f.q);
        auto [it,ok]=ids.emplace(a,ids.size());
        pos[i][j]=it->second;sig.push_back(char(it->second));
    }
    auto it=scan_cache.find(sig);if(it!=scan_cache.end())return it->second;
    U val[8][256]={},Hmask[8];
    vector<int> rows;
    for(int i=0;i<8;i++){
        for(int x=1;x<256;x++)val[i][x]=val[i][x&(x-1)]|(U(1)<<pos[i][__builtin_ctz(x)]);
        Hmask[i]=val[i][255];
        if(find(Hmask,Hmask+i,Hmask[i])==Hmask+i)rows.push_back(i);
    }
    int w[256]={},r[256]={},local[9][9]={};
    r[0]=8;
    for(int x=1;x<256;x++){
        U y=val[__builtin_ctz(x)][x];
        for(int i:rows)if(!(y&~Hmask[i]))w[x]|=1<<i;
        r[x]=pop(w[x]);
    }
    for(int k=3;k<=8;k++)for(int s=3;s<=8;s++)
        for(int y=0;y<256;y++)local[k][s]+=r[y]>=3&&(pop(y)<k||(pop(y)==k&&r[y]>=s));
    map<tuple<int,int,int>,int> sizes;
    int na=0,mx=0;
    for(int x=1;x<256;x++){
        int k=pop(x),s=r[x];if(k<3||s<3)continue;
        int c=1<<k;
        if(c+s*(local[k][s]-c)<=256)continue;
        auto [z,newkey]=sizes.emplace(make_tuple(w[x],k,s),0);
        if(newkey){
            unordered_set<U> ys;
            for(int i:rows)if(w[x]>>i&1)
                for(int y=0;y<256;y++)if(r[y]>=3&&(pop(y)<k||(pop(y)==k&&r[y]>=s)))
                    ys.insert(val[i][y]);
            z->second=ys.size();
        }
        if(z->second>256){na++;mx=max(mx,z->second);}
    }
    return scan_cache[sig]={na,mx};
}
Key concrete(const F&f){
    Z g=f.q;for(auto a:f.d)g=gcd(g,a[4]);
    int n=f.q/g;
    vector<int> d;for(auto a:f.d)d.push_back(a[4]/g);
    vector<int> best;
    for(int u=1;u<n;u++)if(gcd(n,u)==1)for(int a:d){
        vector<int> z;for(int b:d)z.push_back(rem(Z(u)*(b-a),n));
        sort(z.begin(),z.end());if(best.empty()||z<best)best=z;
    }
    return {n,best};
}
map<Key,array<Z,3>> models;
array<Z,5> good,surv;Z invalid,anchors;int largest;
auto begin_time=chrono::steady_clock::now();Z calls=0;
void walk(const F&f,int lo){
    if((++calls&8191)==0 && chrono::duration<double>(chrono::steady_clock::now()-begin_time).count()>251)
        throw 1;
    set<A>d(f.d.begin(),f.d.end());
    if(d.size()!=8){invalid++;return;}
    for(auto a:f.guard)if(d.count(a)){invalid++;return;}
    good[f.p]++;
    auto [na,mx]=pool(f);
    if(na){
        surv[f.p]++;anchors+=na;largest=max(largest,mx);
        if(!f.p){
            auto &a=models[concrete(f)];
            a[0]++;a[1]=max(a[1],Z(na));a[2]=max(a[2],Z(mx));
        }
    }
    if(!f.p)return;
    for(auto &[h,id]:planes(f))if(id>=lo)walk(restrict_to(f,h),id+1);
}
vector<int> basis(const Key&key){
    auto [n,D]=key;vector<vector<int>> inc(n);
    for(int h=0;h<n;h++)for(int x:D)inc[(x+h)%n].push_back(h);
    mt19937 rng(816923);
    vector<int> order(n),col(n);iota(order.begin(),order.end(),0);
    for(int t=0;t<400;t++){
        shuffle(order.begin(),order.end(),rng);
        vector<vector<int>> span(n,{0});bool ok=true;
        for(int x:order){
            bool used[256]={};for(int h:inc[x])for(int j:span[h])used[j]=true;
            vector<int> choices;for(int j=1;j<256;j++)if(!used[j])choices.push_back(j);
            if(choices.empty()){ok=false;break;}
            col[x]=choices[rng()%choices.size()];
            for(int h:inc[x]){auto old=span[h];for(int j:old)span[h].push_back(j^col[x]);}
        }
        if(!ok)continue;
        for(int h=0;h<n;h++){
            set<int>s;
            for(int mask=0;mask<256;mask++){
                int a=0;for(int j=0;j<8;j++)if(mask>>j&1)a^=col[(D[j]+h)%n];
                s.insert(a);
            }
            if(s.size()!=256)abort();
        }
        return col;
    }
    return {};
}
void print_models(){
    for(auto &[key,a]:models){
        cout<<"MODEL n "<<key.first<<" D";for(int x:key.second)cout<<" "<<x;
        cout<<" visits "<<a[0]<<" anchors "<<a[1]<<" maxpool "<<a[2]<<" checked_columns";
        for(int c:basis(key))cout<<" "<<c;cout<<endl;
    }
}
int main(){
    vector<pair<int,int>> sums;
    for(int i=0;i<8;i++)for(int j=0;j<=i;j++)sums.push_back({i,j});
    for(int i=0;i<36;i++)for(int j=0;j<i;j++)
        eq.push_back({sums[i].first,sums[i].second,sums[j].first,sums[j].second,int(eq.size())});
    using T=tuple<int,int,int,vector<int>>;vector<T> ts;
    for(int m=0;m<=7;m++)if(m!=1)
    for(int k=(m?1:0);k<=(m?8/m:0);k++)
    for(int a=1;a<=8;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++){
        if(k*m+a+b+c!=8||(m&&a>=m))continue;
        vector<int>r{a};if(b)r.push_back(b);if(c)r.push_back(c);
        ts.emplace_back(int(r.size())+k-1+!m,m,k,r);
    }
    sort(ts.begin(),ts.end());
    for(auto [p,m,k,r]:ts){
        vector<int>lens(k,m);lens.insert(lens.end(),r.begin(),r.end());
        F f{};f.p=p;f.q=m?m:1;int idx=0;
        for(int i=0;i<(int)lens.size();i++){
            auto point=[&](int j){A a{};if(i)a[i-1]=1;
                if(m)a[4]=rem(j,m);else a[p-1]=j;return a;};
            for(int j=0;j<lens[i];j++)f.d[idx++]=point(j);
            if(i>=k){f.guard.push_back(point(-1));f.guard.push_back(point(lens[i]));}
        }
        good={};surv={};invalid=anchors=largest=0;bool done=true;
        try{walk(f,0);}catch(int){done=false;}
        cout<<(done?"COMPLETE ":"PARTIAL ")<<m<<":"<<k<<":";for(int j:r)cout<<j;
        cout<<" invalid "<<invalid<<" valid[p=0..4]";for(auto j:good)cout<<" "<<j;
        cout<<" survivors[p=0..4]";for(auto j:surv)cout<<" "<<j;
        cout<<" anchor-visits "<<anchors<<" largest "<<largest<<endl;
        if(!done)break;
    }
    print_models();
}
'''
with TemporaryDirectory(prefix="pair_audit8_") as tmp:
    path = Path(tmp)
    (path/"audit.cc").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3",str(path/"audit.cc"),"-o",str(path/"audit")],check=True)
    subprocess.run([str(path/"audit")],check=True,timeout=269)
```
