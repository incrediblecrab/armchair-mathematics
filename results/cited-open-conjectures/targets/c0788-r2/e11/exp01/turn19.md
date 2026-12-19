```python
from pathlib import Path
import tempfile, subprocess

# Resolve the 81 remaining seven-height orbits. The preceding exhaustive
# pass counted 9+120 possible row-type patterns. Rebuild them, prioritizing
# concentrated supports; reaching those exact counts suffices to stop.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using W=unsigned long long;
using A=array<int,7>;
using H=array<int,18>;
using V=array<int,5>;
using Key=array<int,6>;
using Bits=array<W,35>;
constexpr unsigned ALL=(1u<<18)-1,HIGH=0x8888888;
constexpr int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17},pw[]={1,3,9,27,81,243,729};
int pc(unsigned m){return __builtin_popcount(m);}
unsigned rot(unsigned m,int t){return ((m<<t)&ALL)|(m>>(18-t));}
V f[8][5][8],sub3[8][8];
int opt[8],ker[18],reward[7][7][7]; I ch[8][8];
Bits nz[2187],whole;
struct Group{int q=0;map<Key,int> lifts;};
map<Key,Group> gr[8][4];
A y,c,typ,seq;
vector<A> stab;
struct Case{A y,c,s;I S;vector<int>P,Q;};
vector<Case> cases;
I heightcount[8]{},typecount[8]{},done=0,st[12]{},t0=0;
auto start=chrono::steady_clock::now();
void status(){
    printf("Recovered height orbits max6/max7=%lld/%lld; row-type patterns=%lld/%lld; "
           "fully resolved patterns=%lld; canonical-assignment mod3 refinements=%lld "
           "pass triple=%lld mod3 fiber-forced=%lld; mod6 refinements=%lld "
           "flexible=%lld nonflexible passing block=%lld joint systems UNSAT=%lld "
           "lift models examined=%lld\n",heightcount[6],heightcount[7],typecount[6],
           typecount[7],done,st[0],st[1],st[2],st[3],st[4],st[5],st[6],st[7]);
    fflush(stdout);
}
void clockcheck(){
    if(chrono::duration_cast<chrono::seconds>(chrono::steady_clock::now()-start).count()>274){
        puts("TIME BUDGET: counts below are partial.");status();exit(0);
    }
}
void tables(){
    for(auto &a:f)for(auto &b:a)for(auto &v:b)v.fill(20);
    for(auto &a:sub3)for(auto &v:a)v.fill(20);
    for(unsigned m=1;m<=ALL;++m){
        int n=pc(m);if(n>7)continue;
        int z=__builtin_ctz(m),s=0,sum=0;Key q{},r{};
        for(int x=0;x<18;++x)if(m>>x&1){
            if((x-z)%2)s|=1;if((x-z)%3)s|=2;
            ++q[x%3];++r[x%6];sum+=x;
        }
        auto &g=gr[n][s][q];g.q=(s&2?sum:z)%3;g.lifts[r]=(s&1?sum:z)%2;
        opt[n]|=1<<s;
        unsigned d[8]={1};int p=0;
        for(int x=0;x<18;++x)if(m>>x&1)
            for(int k=++p;k;--k)d[k]|=rot(d[k-1],x);
        for(int k=0;k<=n;++k)for(int j=0;j<5;++j){
            unsigned w=0;
            for(unsigned a=d[k];a;a>>=ds[j])w|=a&((1u<<ds[j])-1);
            int b=pc(w)-1;
            f[n][s][k][j]=min(f[n][s][k][j],b);
            f[n][4][k][j]=min(f[n][4][k][j],b);
            if(!(s&2) && j<3){
                int w=0;for(int a=0;a<18;++a)if(d[k]>>a&1)
                    w|=1<<(((a+180-k*(z%3))%18)/3%ds[j]);
                sub3[n][k][j]=min(sub3[n][k][j],pc(w)-1);
            }
        }
    }
    for(int n=0;n<8;++n){
        ch[n][0]=ch[n][n]=1;for(int k=1;k<n;++k)ch[n][k]=ch[n-1][k-1]+ch[n-1][k];
    }
    for(int z=0;z<18;++z)ker[z]=(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
    for(int t=0;t<2187;++t){
        whole[t/64]|=1ULL<<(t%64);
        for(int j=0;j<2187;++j){
            int z=0;for(int i=0;i<7;++i)z+=(t/pw[i]%3)*(j/pw[i]%3);
            if(z%3)nz[j][t/64]|=1ULL<<(t%64);
        }
    }
    for(int mod:{3,6}){
        int d=18/mod;
        for(int n=0;n<=d;++n)for(int k=0;k<=n;++k)reward[mod][n][k]=2;
        for(unsigned m=0;m<(1u<<d);++m){
            int n=pc(m),p=0;unsigned v[7]={1};
            for(int z=0;z<d;++z)if(m>>z&1)
                for(int k=++p;k;--k)v[k]|=((v[k-1]<<z)&((1u<<d)-1))|(v[k-1]>>(d-z));
            for(int k=0;k<=n;++k){
                int size=pc(v[k]),a=size==d?2:2*size>d?1:0;
                reward[mod][n][k]=min(reward[mod][n][k],a);
            }
        }
    }
}
struct Occ{array<unsigned char,7>k;unsigned code;};
vector<Occ> all,valid;
void gen(int i,int rem,int sum,Occ o){
    if(i==7){if(!rem && sum%18==0)all.push_back(o);return;}
    for(int k=max(0,rem-7*(6-i));k<=min(rem,7);++k){
        Occ v=o;v.k[i]=k;v.code|=k<<(4*i);gen(i+1,rem-k,sum+k*y[i],v);
    }
}
struct GF2{
    unsigned piv[14]{};
    bool add(unsigned z){
        while(z&16383){int i=__builtin_ctz(z);if(!piv[i]){piv[i]=z;return true;}z^=piv[i];}
        return !z;
    }
};
bool canonical(int t,int p){
    // CRT allows independent affine changes x -> ax+by+d mod 2 and 3.
    for(int a=1;a<p;++a)for(int b=0;b<p;++b)for(int d=0;d<p;++d){
        int z=0,v=t,m=1;
        for(int i=0;i<7;++i,v/=p,m*=p){
            int mult=(typ[i]&(p==2?1:2))?c[i]:1;
            z+=m*((a*(v%p)+mult*(b*y[i]+d))%p);
        }
        if(z<t)return false;
    }
    return true;
}
I currentS;
bool test(const vector<Occ>&oc,unsigned &mono,bool complete){
    unsigned mixed=0,m3=0;GF2 eq;Bits ok=whole;
    auto fix=[&](int i){return eq.add((1u<<(7+i))^((c[i]&1)?1u<<i:0));};
    for(int i=0;i<7;++i)if(typ[i]!=4){
        if(typ[i]&1)mixed|=1u<<i;else mono|=1u<<i;
        if(!(typ[i]&2))m3|=1u<<i;
    }
    if(mono&mixed)return false;
    for(unsigned v=mono;v;v&=v-1)if(!fix(__builtin_ctz(v)))return false;
    unsigned old;
    do{
        old=mono;
        for(auto &o:oc){
            V b{},w{};int proj=0;unsigned part=0,pform=0;
            for(int i=0;i<7;++i){
                int k=o.k[i];if(!k)continue;
                if(k==c[i]){pform|=1u<<(7+i);continue;}
                part|=1u<<i;if(k&1)pform|=1u<<i;
                auto &v=f[c[i]][typ[i]][k];
                for(int j=0;j<5;++j)b[j]+=v[j];
                if(m3>>i&1){for(int j=0;j<3;++j)w[j]+=sub3[c[i]][k][j];}
                else proj+=v[1];
            }
            if(b[1]>=2 && b[3]>=8 && (!(part&~mono) || (b[2]>=5 && b[4]>=17))){
                if(part&mixed)return false;
                for(unsigned v=part&~mono;v;v&=v-1)if(!fix(__builtin_ctz(v)))return false;
                mono|=part;if(!eq.add(pform|16384))return false;
            }
            bool fibre=w[0]>=1 && w[1]>=2 && w[2]>=5;
            bool only3=b[0]>=1 && b[2]>=5 && b[3]>=8 && b[4]>=17;
            if((fibre && proj>=2) || (only3 && b[1]>=2))return false;
            if(complete && !(part&~m3) && (fibre || only3)){
                int form=0;for(int i=0;i<7;++i)
                    form+=pw[i]*((m3>>i&1)?o.k[i]%3:int(o.k[i]==c[i]));
                bool any=false;for(int j=0;j<35;++j)any|=(ok[j]&=nz[form][j])!=0;
                if(!any)return false;
            }
        }
    }while(mono!=old);
    if(complete){
        Case v{y,c,typ,currentS,{},{}};
        for(int t=0;t<128;++t){
            unsigned a=16384;
            for(int i=0;i<7;++i)if(t>>i&1){
                if(!(mixed>>i&1))a|=1u<<i;
                if((mixed>>i&1) || (c[i]&1))a|=1u<<(7+i);
            }
            bool pass=true;for(unsigned p:eq.piv)if(pc(a&p)&1)pass=false;
            if(pass && canonical(t,2))v.P.push_back(t);
        }
        for(int t=0;t<2187;++t)if((ok[t/64]>>(t%64)&1) && canonical(t,3))v.Q.push_back(t);
        assert(!v.P.empty() && !v.Q.empty());cases.push_back(move(v));
    }
    return true;
}
void branch(int depth,unsigned mono){
    while(depth<7 && typ[seq[depth]]!=4)++depth;
    if(!test(valid,mono,depth==7) || depth==7)return;
    int i=seq[depth];
    for(int s=0;s<4;++s)if((opt[c[i]]>>s&1) && (!(mono>>i&1) || !(s&1))){
        typ[i]=s;branch(depth+1,mono);
    }
    typ[i]=4;
}
void screen(I S){
    unsigned code=HIGH,mono=0;
    for(int i=0;i<7;++i){
        code+=c[i]<<(4*i);seq[i]=i;typ[i]=c[i]==7?3:c[i]==1?0:4;
        if(c[i]==1)mono|=1u<<i;
    }
    stable_sort(seq.begin(),seq.end(),[](int a,int b){return c[a]>c[b];});
    valid.clear();size_t j=0;
    for(;j<all.size() && valid.size()<48;++j)if(((code-all[j].code)&HIGH)==HIGH)valid.push_back(all[j]);
    if(!test(valid,mono,false))return;
    for(;j<all.size();++j)if(((code-all[j].code)&HIGH)==HIGH)valid.push_back(all[j]);
    if(!test(valid,mono,false))return;
    auto n=cases.size();currentS=S;branch(0,mono);
    if(cases.size()>n){
        int m=*max_element(c.begin(),c.end());++heightcount[m];typecount[m]+=cases.size()-n;
    }
}
using DP=array<array<I,18>,19>;
void counts(int i,int rem,const DP &pre){
    if(i<6){
        DP d=pre;
        for(int a=1;a<=min(7,rem-(6-i));++a){
            for(int k=min(18,37-rem+a);k;--k){
                int t=y[i];
                for(int z=0;z<t;++z)d[k][z]+=d[k-1][z+18-t];
                for(int z=t;z<18;++z)d[k][z]+=d[k-1][z-t];
            }
            if(rem-a<=7*(6-i)){c[i]=a;counts(i+1,rem-a,d);}
        }
        return;
    }
    c[6]=rem;
    for(auto &p:stab){
        int cmp=0;for(int j=0;j<7;++j)if((cmp=c[j]-c[p[j]]))break;
        if(cmp>0)return;
    }
    I S=0;
    for(int a=0;a<=rem;++a){
        I x=0;for(int z=0;z<18;++z)x+=pre[18-a][z]*ker[(z+a*y[6])%18];
        S+=x*ch[rem][a];
    }
    if(S<=0)screen(S);
}
void recover(){
    vector<bool> seen(1<<18);vector<pair<int,unsigned>> reps;
    for(unsigned m=1;m<=ALL;++m){
        if(seen[m] || pc(m)!=7)continue;
        for(int u:units)for(int b=0;b<18;++b){
            unsigned a=0;for(int z=0;z<18;++z)if(m>>z&1)a|=1u<<((u*z+b)%18);
            seen[a]=true;
        }
        array<int,6> r{};for(int z=0;z<18;++z)r[z%6]+=(m>>z)&1;
        sort(r.rbegin(),r.rend());reps.emplace_back(-10*r[0]-r[1],m);
    }
    sort(reps.begin(),reps.end());DP d{};d[0][0]=1;int nr=0;
    for(auto [unused,m]:reps){
        clockcheck();int ix[18]{},n=0;
        for(int t=0;t<18;++t)if(m>>t&1){ix[t]=n;y[n++]=t;}
        stab.clear();for(int u:units)for(int b=0;b<18;++b){
            unsigned q=0;A p{};for(int i=0;i<7;++i){int t=(u*y[i]+b)%18;q|=1u<<t;p[i]=ix[t];}
            if(q==m)stab.push_back(p);
        }
        all.clear();gen(0,18,0,{});
        auto priority=[](const Occ&o){int p=0;for(int k:o.k)p+=(k-3)*(k-3);return p;};
        stable_sort(all.begin(),all.end(),[&](const Occ&a,const Occ&b){return priority(a)<priority(b);});
        counts(0,37,d);++nr;
        if(cases.size()==129)break;
    }
    assert(heightcount[6]==5 && heightcount[7]==76 && typecount[6]==9 && typecount[7]==120);
    printf("Rebuilt all 81 surviving height orbits and 129 type patterns after %d support representatives.\n",nr);
    fflush(stdout);
}
map<H,I> memo;
I score(H h){
    rotate(h.begin(),max_element(h.begin(),h.end()),h.end());
    auto it=memo.find(h);if(it!=memo.end())return it->second;
    DP d{};d[0][0]=1;int n=0;
    for(int t=0;t<18;++t)for(int a=0;a<h[t];++a)
        for(int k=min(18,++n);k;--k){
            for(int z=0;z<t;++z)d[k][z]+=d[k-1][18+z-t];
            for(int z=t;z<18;++z)d[k][z]+=d[k-1][z-t];
        }
    I S=0;for(int z=0;z<18;++z)S+=ker[z]*d[18][z];
    if(memo.size()<200000)memo[h]=S;
    return S;
}
struct Cell{int y,r,c;};
vector<Cell> cl;
array<Key,7> rows3,rows6;
void makecells(const array<Key,7>&rows,int mod){
    cl.clear();for(int i=0;i<7;++i)for(int r=0;r<mod;++r)if(rows[i][r])cl.push_back({y[i],r,rows[i][r]});
    sort(cl.begin(),cl.end(),[](Cell a,Cell b){return a.c>b.c;});
}
bool flexible(int mod){
    unsigned d[19][6][3]{};d[0][0][0]=1;int n=0;
    for(auto [y,r,c]:cl){
        for(int k=min(18,n+c);k>0;--k)for(int a=max(1,k-n);a<=min(k,c);++a){
            int e=reward[mod][c][a],t=a*y%18;
            for(int r0=0;r0<mod;++r0){
                auto &old=d[k-a][r0],&v=d[k][(r0+a*r)%mod];
                for(int j=0;j<3;++j)v[j]|=rot(old[max(0,j-e)],t);
            }
        }
        n+=c;if(d[18][0][2]&1)return true;
    }
    return false;
}
// Lazy exact high-digit solver: each actual zero-subset yields a necessary
// equality/disequality for all lifts of the same mod-6 profile.
using Form=array<unsigned char,38>;
int nv;
struct Basis{
    array<Form,37> p{};
    bool add(Form a){
        for(int i=0;i<nv;++i)if(a[i]){
            int k=a[i];
            if(!p[i][i]){
                for(int j=i;j<=nv;++j)p[i][j]=(k*a[j])%3;
                return true;
            }
            for(int j=i;j<=nv;++j)a[j]=(a[j]+(3-k)*p[i][j])%3;
        }
        return a[nv]==0;
    }
};
bool solve(const Basis&b,const vector<Form>&ne,Form&v){
    if((++t0&4095)==0)clockcheck();
    v={};
    for(int i=nv-1;i>=0;--i)if(b.p[i][i]){
        int z=b.p[i][nv];for(int j=i+1;j<nv;++j)z+=2*b.p[i][j]*v[j];
        v[i]=z%3;
    }
    for(Form f:ne){
        int z=0;for(int i=0;i<nv;++i)z+=f[i]*v[i];
        if(z%3!=f[nv])continue;
        int rhs=f[nv];
        for(int a:{1,2}){
            f[nv]=(rhs+a)%3;Basis nb=b;
            if(nb.add(f) && solve(nb,ne,v))return true;
        }
        return false;
    }
    return true;
}
void joint(){
    nv=0;vector<int> idx;
    for(auto a:cl)idx.push_back(a.c==3?-1:nv++);
    Basis b;vector<Form> ne;Form v;
    while(solve(b,ne,v)){
        ++st[7];clockcheck();
        vector<array<int,3>> pts;
        for(int i=0;i<(int)cl.size();++i)for(int u=0;u<3;++u){
            auto a=cl[i];if(a.c==3 || (a.c==1)==(u==v[idx[i]]))pts.push_back({a.r+6*u,a.y,i});
        }
        assert(pts.size()==37);
        unsigned d[38][19][18]{};d[0][0][0]=1;
        for(int i=0;i<37;++i){
            auto [x,y,j]=pts[i];
            for(int k=0;k<=min(i+1,18);++k)for(int z=0;z<18;++z)
                d[i+1][k][z]=d[i][k][z]|(k?rot(d[i][k-1][(18+z-y)%18],x):0);
        }
        if(!(d[37][18][0]&1)){
            I dp[19][18][18]{};dp[0][0][0]=1;int n=0;
            set<pair<int,int>> uniq;
            for(auto [x,y,j]:pts){
                uniq.emplace(x,y);
                for(int k=min(18,++n);k;--k)for(int z=0;z<18;++z)for(int t=0;t<18;++t)
                    dp[k][z][t]+=dp[k-1][(z+18-x)%18][(t+18-y)%18];
            }
            assert(uniq.size()==37 && dp[18][0][0]==0);
            printf("COUNTEREXAMPLE independent descending integer DP N=%lld:",dp[18][0][0]);
            for(auto [x,y,j]:pts)printf(" (%d,%d)",x,y);
            puts("");exit(0);
        }
        vector<int> k(cl.size());int a=18,x=0,y=0;
        for(int i=37;i>0 && a;--i)if(!(d[i-1][a][y]>>x&1)){
            auto [xx,yy,j]=pts[i-1];x=(x+18-xx)%18;y=(y+18-yy)%18;--a;++k[j];
        }
        assert(!a && !x && !y);
        Form f{};int sum=0,pd=0;
        for(int j=0;j<(int)cl.size();++j)if(k[j]){
            auto cell=cl[j];sum+=k[j]*cell.r;
            if(cell.c==3){assert(k[j]==3);continue;}
            if(cell.c==2 && k[j]==1)++pd;
            f[idx[j]]=cell.c==2 && k[j]==2?2:1;
        }
        assert(pd<=1 && sum%6==0);f[nv]=(3-(sum/6)%3)%3;
        if(pd){if(!b.add(f))break;}else ne.push_back(f);
    }
    ++st[6];
}
const Group* selected[7];
const Case *cur;
I tr;
void six(int i,int p){
    if(i<7){
        int j=seq[i];
        for(auto &[k,a]:selected[j]->lifts)if((p>>j&1)==a){rows6[j]=k;six(i+1,p);}
        return;
    }
    if((++st[3]&8191)==0)clockcheck();
    makecells(rows6,6);if(flexible(6)){++st[4];return;}
    I block=tr;
    for(int a=0;a<2;++a)for(int u=0;u<3;++u){
        H h{};for(auto [y,s,c]:cl)h[(10*(y+3*u*s)+9*(s+a*y))%18]+=c;
        block+=score(h);
    }
    if(block>0 || 3*tr>block)return;
    ++st[5];joint();
}
void three(int i,int q){
    if(i<7){
        int j=seq[i];
        for(auto &[k,g]:gr[c[j]][typ[j]])if(q/pw[j]%3==g.q){
            selected[j]=&g;rows3[j]=k;three(i+1,q);
        }
        return;
    }
    if((++st[0]&8191)==0)clockcheck();
    tr=cur->S;
    for(int u:{6,12}){
        H h{};for(int j=0;j<7;++j)for(int r=0;r<3;++r)h[(y[j]+u*r)%18]+=rows3[j][r];
        tr+=score(h);
    }
    if(tr>0 || 3*cur->S>tr)return;
    ++st[1];makecells(rows3,3);if(flexible(3)){++st[2];return;}
    for(int p:cur->P)six(0,p);
}
int main(){
    tables();recover();
    for(auto &v:cases){
        clockcheck();cur=&v;y=v.y;c=v.c;typ=v.s;iota(seq.begin(),seq.end(),0);
        for(int q:v.Q)three(0,q);
        ++done;if(done%32==0)status();
    }
    assert(done==129 && st[5]==st[6]);status();
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"nested7"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
