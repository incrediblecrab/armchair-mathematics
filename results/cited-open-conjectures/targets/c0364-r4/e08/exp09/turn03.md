```python
import pathlib, shutil, subprocess, tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using P=array<int,8>; using H=array<int,45>; using U=array<int8_t,21>;
using B=uint64_t;
struct Mask{B a=0,b=0;};
Mask meet(Mask x,Mask y){return {x.a&y.a,x.b&y.b};}
bool sub(Mask x,Mask y){return !(x.a&~y.a)&&!(x.b&~y.b);}
int wt(Mask x){return __builtin_popcountll(x.a)+__builtin_popcountll(x.b);}
bool has(Mask x,int i){return ((i<64?x.a:x.b)>>(i%64))&1;}
void setbit(Mask& x,int i){(i<64?x.a:x.b)|=B(1)<<(i%64);}
int ix(int i,int j){return j*(j+1)/2+i;}
P add(P x,P y){for(int i=0;i<8;i++)x[i]+=y[i];return x;}
int sz(P x){int z=0;for(int a:x)z+=a;return z;}
array<array<int,4>,84>D,E;
void init(){
    int k=0;
    for(int j=2;j<=8;j++)for(int i=1;i<j;i++)
        D[k++]={ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1)};
    for(int j=1;j<=7;j++)for(int i=1;i<=j;i++)
        D[k++]={ix(i-1,j),ix(i,j),ix(i-1,j-1),ix(i,j+1)};
    for(int j=1;j<=7;j++)for(int i=1;i<=j;i++)
        D[k++]={ix(i,j),ix(i,j+1),ix(i-1,j),ix(i+1,j+1)};
    int id[45]{};k=0;
    for(int j=2;j<=7;j++)for(int i=1;i<j;i++)id[ix(i,j)]=++k;
    for(int r=0;r<84;r++)for(int i=0;i<4;i++)E[r][i]=id[D[r][i]];
}
int sl(const H&h,int q){auto [a,b,c,d]=D[q];return h[a]+h[b]-h[c]-h[d];}
struct LR{
    P l,m,n;int a[9][9]{},used[9][9]{},cap[9][9]{},suf[9][10]{},len[9]{};
    int ct,lim;bool save;H h[2];
    void row(int r){
        if(r==9){
            if(save && ct<2){
                H &v=h[ct];v[0]=0;
                for(int j=1;j<=8;j++)for(int i=0;i<=j;i++)
                    v[ix(i,j)]=v[ix(min(i,j-1),j-1)]+l[j-1]+a[j][i];
            }
            ct++;return;
        }
        suf[r][r+1]=0;
        for(int k=r;k>=1;k--){
            int z=m[k-1]-used[r-1][k];
            if(k>1)z=min(z,used[r-1][k-1]-used[r-1][k]);
            cap[r][k]=z;suf[r][k]=z+suf[r][k+1];
        }
        if(suf[r][1]>=len[r])letter(r,1,0);
    }
    void letter(int r,int k,int prev){
        if(k>r){
            for(int t=1;t<=r;t++)used[r][t]=used[r-1][t]+a[r][t]-a[r][t-1];
            row(r+1);return;
        }
        int lo=max(prev,len[r]-suf[r][k+1]),hi=min(len[r],prev+cap[r][k]);
        if(r>1)hi=min(hi,l[r-2]-l[r-1]+a[r-1][k-1]);
        for(int v=lo;v<=hi && ct<lim;v++){a[r][k]=v;letter(r,k+1,v);}
    }
    int run(P L,P M,P N,int limit,bool keep=false){
        l=L;m=M;n=N;ct=0;lim=limit;save=keep;
        if(sz(l)+sz(m)!=sz(n))return 0;
        for(int i=0;i<8;i++){
            len[i+1]=n[i]-l[i];
            if(len[i+1]<0 || len[i+1]>m[0] || n[i]<m[i] || n[i]-m[i]>l[0])return 0;
        }
        row(1);return ct;
    }
};
struct Rec{int i,j,k,det;Mask t;};
struct Move{U v;Mask neg;int w;};
U neg(U v){for(auto& x:v)x=-x;return v;}
struct Tab{
    B m[11][256]{};
    void put(int k,Mask msk){
        for(int j=0;j<11;j++){
            unsigned byte=255&(j<8?(msk.a>>(8*j)):(msk.b>>(8*(j-8))));
            if(byte)for(int z=1;z<256;z++)if(z&byte)m[j][z]|=B(1)<<k;
        }
    }
    B block(B a,B b)const{
        return m[0][(uint8_t)a]|m[1][(uint8_t)(a>>8)]|m[2][(uint8_t)(a>>16)]|
               m[3][(uint8_t)(a>>24)]|m[4][(uint8_t)(a>>32)]|m[5][(uint8_t)(a>>40)]|
               m[6][(uint8_t)(a>>48)]|m[7][(uint8_t)(a>>56)]|
               m[8][(uint8_t)b]|m[9][(uint8_t)(b>>8)]|m[10][(uint8_t)(b>>16)];
    }
};
// Propagate x_p >= x_q comparisons on zero-boundary variations.
// Opposite comparisons force equality. After quotienting, if <=2 free
// coordinates remain, the shared nonzero U makes the final cone elementary.
int dimension(Mask t,const U&u){
    unsigned g[22],old[22];for(int i=0;i<22;i++)g[i]=1u<<i;
    do{
        copy(g,g+22,old);
        for(int k=0;k<22;k++)for(int i=0;i<22;i++)if((g[i]>>k)&1)g[i]|=g[k];
        for(int q=0;q<84;q++)if(has(t,q)){
            auto [a,b,c,d]=E[q];
            if(g[c]&(1u<<a))g[b]|=1u<<d;
            if(g[c]&(1u<<b))g[a]|=1u<<d;
            if(g[d]&(1u<<a))g[b]|=1u<<c;
            if(g[d]&(1u<<b))g[a]|=1u<<c;
            if(a==b && c==d)g[a]|=1u<<c;
        }
    }while(!equal(g,g+22,old));
    int cl[22],n=0;
    for(int i=0;i<22;i++){
        int j=0;while(j<i && (!(g[i]&(1u<<j))||!(g[j]&(1u<<i))))j++;
        cl[i]=j==i?n++:cl[j];
    }
    if(n!=3)return n-1;
    int side=0;
    for(int q=0;q<84;q++)if(has(t,q)){
        int coeff[3]{};
        for(int j=0;j<4;j++)coeff[cl[E[q][j]]]+=j<2?1:-1;
        int v=coeff[1]?coeff[1]:coeff[2];
        if(v){int sign=v>0?1:-1;if(side==-sign)return 1;side=sign;}
    }
    return side?2:-2; // -2 denotes a whole plane, so W is relative interior.
}
uint64_t mix(uint64_t x){
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
vector<P> ps;
void gen(P& p,int j,int hi){
    if(j==7){ps.push_back(p);return;}
    for(int v=0;v<=hi;v++){p[j]=v;gen(p,j+1,v);}
}
void pp(P x){cout<<"(";for(auto y:x)cout<<y<<",";cout<<")";}
int main(){
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    init();P tmp{};gen(tmp,0,4);assert(ps.size()==330);
    vector<int> s;for(P p:ps)s.push_back(sz(p));
    map<U,vector<Rec>> groups;LR lr;int catalog=0;
    for(int i=0;i<330;i++)for(int j=0;j<330;j++)for(int k=0;k<330;k++){
        int z=s[i]+s[j]-s[k];
        if(z<0 || z%8 || z/8>min(ps[i][0],ps[j][0]))continue;
        P n=ps[k];for(int& x:n)x+=z/8;
        if(lr.run(ps[i],ps[j],n,3,true)!=2)continue;
        H x=lr.h[0],y=lr.h[1];if(y<x)swap(x,y);
        U u;int a=0;for(int r=2;r<=7;r++)for(int b=1;b<r;b++)u[a++]=y[ix(b,r)]-x[ix(b,r)];
        Mask m;
        for(int q=0;q<84;q++){int v=sl(x,q),w=sl(y,q);assert(min(v,w)>=0);if(v+w==0)setbit(m,q);}
        groups[u].push_back({i,j,k,z/8,m});catalog++;
    }
    assert(catalog==439244 && groups.size()==1563);
    map<U,int> vs;for(auto& [u,rs]:groups){vs[u]=1;vs[neg(u)]=1;}
    for(int i=0;i<21;i++)for(int j=i;j<21;j++){U u{};u[i]=u[j]=1;vs[u]=vs[neg(u)]=1;}
    vector<Move> moves;
    for(auto& [u,unused]:vs){
        H h{};int k=0,w=0;for(int j=2;j<=7;j++)for(int i=1;i<j;i++){
            w+=abs(u[k]);h[ix(i,j)]=u[k++];
        }
        Mask m;bool ok=true;
        for(int q=0;q<84;q++){int v=sl(h,q);if(v< -1){ok=false;break;}if(v<0)setbit(m,q);}
        if(ok)moves.push_back({u,m,w});
    }
    sort(moves.begin(),moves.end(),[](auto&x,auto&y){
        return make_tuple(x.w!=1,wt(x.neg),x.w,x.v)<make_tuple(y.w!=1,wt(y.neg),y.w,y.v);
    });
    int nm=min(1024,(int)moves.size()),nb=(nm+63)/64;vector<Tab> f(nb);
    for(int k=0;k<nm;k++)f[k/64].put(k%64,moves[k].neg);
    cout<<"catalog "<<catalog<<" directions "<<groups.size()<<" sieve moves "<<nm<<" seconds "<<sec()<<endl;
    uint64_t pairs=0,line=0,four=0,live=0,sample=0,sfour=0,hard=0;map<int,int> dims;
    int ng=0,nmin=0,maxmin=0,shown=0;
    for(auto& [u,rs]:groups){
        int n=rs.size();vector<Mask> mins;
        for(auto r:rs)mins.push_back(r.t);
        sort(mins.begin(),mins.end(),[](Mask x,Mask y){return make_tuple(wt(x),x.a,x.b)<make_tuple(wt(y),y.a,y.b);});
        vector<Mask> antichain;
        for(Mask x:mins){
            bool redundant=false;
            for(Mask y:antichain)if(sub(y,x)){redundant=true;break;}
            if(!redundant)antichain.push_back(x);
        }
        int na=antichain.size(),nt=(na+63)/64;
        nmin+=na;maxmin=max(maxmin,na);
        vector<Tab> at(nt);vector<B> valid(nt),eligible(nb);
        for(int k=0;k<na;k++){at[k/64].put(k%64,antichain[k]);valid[k/64]|=B(1)<<(k%64);}
        U rev=neg(u);
        for(int k=0;k<nm;k++)if(moves[k].v!=u && moves[k].v!=rev)eligible[k/64]|=B(1)<<(k%64);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
            auto &x=rs[i],&y=rs[j];Mask t=meet(x.t,y.t);pairs++;
            int k=0;while(k<nb && !(eligible[k]&~f[k].block(t.a,t.b)))k++;
            if(k<nb){four++;continue;}
            k=0;while(k<nt && !(valid[k]&~at[k].block(~t.a,~t.b)))k++;
            if(k<nt){line++;continue;}
            live++;
            if(mix(pairs)&1023)continue;
            sample++;
            P l=add(ps[x.i],ps[y.i]),m=add(ps[x.j],ps[y.j]),v=add(ps[x.k],ps[y.k]);
            for(int& z:v)z+=x.det+y.det;
            int c=lr.run(l,m,v,4);assert(c>=3);
            if(c==4){sfour++;continue;}
            int d=dimension(t,u);dims[d]++;
            if(d>2 || d<0){
                hard++;
                if(shown++<4){
                    cout<<"unresolved upper bound "<<d<<" sum ";pp(l);pp(m);pp(v);
                    cout<<" mask "<<t.a<<" "<<t.b<<" summands ";
                    pp(ps[x.i]);pp(ps[x.j]);pp(ps[x.k]);cout<<"+"<<x.det<<" and ";
                    pp(ps[y.i]);pp(ps[y.j]);pp(ps[y.k]);cout<<"+"<<y.det<<endl;
                }
            }
        }
        ng++;if(sec()>245)break;
    }
    cout<<"groups "<<ng<<" total minimal masks "<<nmin<<" largest antichain "<<maxmin
        <<"\nmatched pairs "<<pairs<<" explicit fourth "<<four<<" line certified "<<line<<" unresolved "<<live
        <<"\nsampled unresolved "<<sample<<" fourth by tableau count "<<sfour<<" base-three by cone dimension/upper bound:";
    for(auto [d,k]:dims)cout<<" "<<d<<":"<<k;
    cout<<"\nhard sample cases "<<hard<<" seconds "<<sec()<<endl;
}
'''
cc = shutil.which("c++") or shutil.which("g++")
with tempfile.TemporaryDirectory() as td:
    w = pathlib.Path(td)
    (w/"search.cpp").write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", "search.cpp", "-o", "search"], cwd=w, check=True)
    subprocess.run([str(w/"search")], cwd=w, check=True)
```
