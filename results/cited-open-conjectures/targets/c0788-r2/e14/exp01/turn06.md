```python
from pathlib import Path
import base64, shutil, subprocess, tempfile, zlib

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using I=int64_t; using M=unsigned; using W=uint64_t;
constexpr M ALL=(1u<<18)-1;
constexpr int U[]={1,5,7,11,13,17};
inline M rot(M a,int t){return ((a<<t)&ALL)|(a>>(18-t));}
int weight(int t){return 108*(t==0)-36*(t%9==0)-24*(t%6==0)+8*(t%3==0)-3*(t%2==0)+1;}
I ch[38][38];int cap,Y[9],c[18],sid;M tail[10][29];vector<array<int,18>> stab;
struct DP{I f[20][18];};
void add(DP& a,int y,int n){
    for(int j=min(19,n);j;--j){
        for(int t=0;t<18-y;++t)a.f[j][t]+=a.f[j-1][t+y];
        for(int t=18-y;t<18;++t)a.f[j][t]+=a.f[j-1][t+y-18];
    }
}
M bound_(const DP& d,int q,M p){
    int n=37-q;const I zero[18]={};const I *a[15],*b[15];I mul[15],s=0;
    for(int k=0;k<=q/2;++k){
        int j=18-k;a[k]=j<=n?d.f[j]:zero;b[k]=j+1<=n?d.f[j+1]:zero;
        mul[k]=ch[q][k]*(2*k==q?1:2);
        s+=mul[k]*(*min_element(a[k],a[k]+18)+*min_element(b[k],b[k]+18));
    }
    if(s>0)return 0;
    if(__builtin_popcount(p)>6)return p;
    M keep=0;
    for(M pp=p;pp;pp&=pp-1){
        int v=__builtin_ctz(pp);I l=0;
        for(int k=0;k<=q/2;++k){
            I m=INT64_MAX;
            for(int t=0;t<v;++t)m=min(m,a[k][t]+b[k][t+18-v]);
            for(int t=v;t<18;++t)m=min(m,a[k][t]+b[k][t-v]);
            l+=mul[k]*m;
        }
        if(l<=0)keep|=1u<<v;
    }
    return keep;
}

int width_[19][8][8][4],divs[19][4]={{0}};
W Z[2187][3][35];
void init(){
    divs[18][0]=6;divs[18][1]=9;divs[18][2]=18;
    divs[9][0]=3;divs[9][1]=9;
    divs[6][0]=2;divs[6][1]=3;divs[6][2]=6;
    for(int g:{6,9,18}){
        for(auto &a:width_[g])for(auto &b:a)fill(b,b+4,40);
        for(M m=1;m<(1u<<g);++m){
            int L=__builtin_popcount(m);if(L>7)continue;
            M sums[8]={1},full=(1u<<g)-1;int top=0;
            for(M p=m;p;p&=p-1){
                int x=__builtin_ctz(p);++top;
                for(int k=top;k;--k)sums[k]|=((sums[k-1]<<x)&full)|(sums[k-1]>>(g-x));
            }
            for(int k=0;k<=L;++k)for(int j=0;divs[g][j];++j){
                int d=divs[g][j];M z=0,dmask=(1u<<d)-1;
                for(int t=0;t<g;t+=d)z|=sums[k]>>t;
                z&=dmask;bool per=false;
                for(int p:{2,3})if(d%p==0){
                    int b=d/p;
                    if((((z<<b)&dmask)|(z>>(d-b)))==z)per=true;
                }
                if(!per)width_[g][L][k][j]=min(width_[g][L][k][j],__builtin_popcount(z)-1);
            }
        }
    }
    for(int a=0;a<2187;++a)for(int b=0;b<2187;++b){
        int s=0;for(int u=a,v=b;u&&v;u/=3,v/=3)s+=(u%3)*(v%3);
        Z[a][s%3][b/64]|=W(1)<<(b%64);
    }
    ch[0][0]=1;for(int n=1;n<=37;++n){ch[n][0]=1;for(int k=1;k<=n;++k)ch[n][k]=ch[n-1][k-1]+ch[n-1][k];}
}
int yl[9],C[9],K[9],low_[9],high_[9],ls[10],hs[10],power_[9],cut;
int w[9][8][3],suffix[10][3];
struct Occ{uint16_t code,par;unsigned char k[9];};
vector<Occ> occ;
void os(int i,int left,int h,int a,int b,int e,int code,int par){
    if(left<ls[i]||left>hs[i]||a+suffix[i][0]<5||b+suffix[i][1]<8||e+suffix[i][2]<17)return;
    if(i==9){
        if(h%18)return;
        Occ o;o.code=code;o.par=par;for(int j=0;j<9;++j)o.k[j]=K[j];occ.push_back(o);return;
    }
    for(int k=max(low_[i],left-hs[i+1]);k<=min(high_[i],left-ls[i+1]);++k){
        K[i]=k;int *v=w[i][k];
        os(i+1,left-k,h+k*yl[i],a+v[0],b+v[1],e+v[2],code+(k%3)*power_[i],par|((k&1)<<i));
    }
}
void prepare(){
    int heavy=0;
    for(int i=0;i<9;++i){
        bool core=C[i]>=cut;heavy+=(core&&C[i]>=4);
        low_[i]=core?1:0;high_[i]=core?C[i]-1:1;
        for(int k=low_[i];k<=high_[i];++k)for(int j=0;j<3;++j)w[i][k][j]=core?width_[18][C[i]][k][j]:0;
    }
    assert(heavy>=2);
    for(int i=8;i>=0;--i){
        hs[i]=hs[i+1]+high_[i];ls[i]=ls[i+1]+low_[i];
        for(int j=0;j<3;++j){
            int mx=0;for(int k=low_[i];k<=high_[i];++k)mx=max(mx,w[i][k][j]);
            suffix[i][j]=suffix[i+1][j]+mx;
        }
    }
    occ.clear();os(0,18,0,0,0,0,0,0);
}
bool parityok(){
    int basis[9]={};
    for(auto&o:occ){
        int v=2*o.par+1;
        while(v>1){
            int j=30-__builtin_clz(unsigned(v));
            if(!basis[j]){basis[j]=v;break;}v^=basis[j];
        }
        if(v==1)return true;
    }
    return false;
}
bool bad3(int ex,int b,W *need){
    fill(need,need+35,~W(0));need[34]=(W(1)<<11)-1;
    int live[35],n=35;for(int j=0;j<n;++j)live[j]=j;
    for(auto&o:occ){
        int lo=ex<0?0:max(0,int(o.k[ex])-C[ex]+b);
        int hi=ex<0?0:min(b,int(o.k[ex]));
        if(hi-lo>=2)return false;
        const W *z=Z[o.code][(3-lo%3)%3],*z2=Z[o.code][(3-hi%3)%3];
        for(int i=0;i<n;){
            int j=live[i];need[j]&=~(z[j]|z2[j]);
            if(!need[j])live[i]=live[--n];else ++i;
        }
        if(!n)return false;
    }
    return true;
}
bool quick(){
    for(int t:{4,3,2}){
        cut=t;prepare();if(occ.empty()||!parityok())continue;
        W bad[35];bool ok=!bad3(-1,0,bad);
        for(int i=0;i<9&&ok;++i)if(C[i]>=cut)
            for(int b=1;b<=C[i]/2&&ok;++b)ok=!bad3(i,b,bad);
        if(ok)return true;
    }
    return false;
}

struct Cell{int y,r,L;};
Cell cell[10];int nc,mod_,g_,target[3],ord_[10][8],remW[11][3];M reach[11][19];
void cells(int m,int label,int ex,int minority){
    nc=0;mod_=m;g_=18/m;
    for(int i=0;i<9;++i){
        int r=m==2?(label>>i&1):(power_[i]?label/power_[i]%3:0);
        int L=C[i]>=cut?C[i]:1;
        cell[nc++]={yl[i],r,L-(i==ex?minority:0)};
        if(i==ex)cell[nc++]={yl[i],(r+1)%3,minority};
    }
}
bool liftrec(int i,int left,int h,int r,int a,int b,int e){
    if(!(reach[i][left]>>((18-h%18)%18)&1u))return false;
    if(a+remW[i][0]<target[0]||b+remW[i][1]<target[1]||e+remW[i][2]<target[2])return false;
    if(i==nc)return !(r%mod_)&&a>=target[0]&&b>=target[1]&&e>=target[2];
    auto v=cell[i];
    for(int j=0;j<=v.L;++j){
        int k=ord_[i][j];if(k>left)continue;
        int *u=width_[g_][v.L][k];
        if(liftrec(i+1,left-k,h+k*v.y,r+k*v.r,a+u[0],b+u[1],e+(target[2]?u[2]:0)))return true;
    }
    return false;
}
// x=r+m*t, t in C_{18/m}. Widths in all nontrivial stabilizer quotients
// force all possible t-sums, including the carry -sum(k*r)/m.
bool lift(){
    for(int j=0;j<3;++j){int d=divs[g_][j];target[j]=d?d-1:0;remW[nc][j]=0;}
    for(int l=0;l<=18;++l)reach[nc][l]=(l==0);
    for(int i=nc-1;i>=0;--i){
        Cell v=cell[i];for(int j=0;j<=v.L;++j)ord_[i][j]=j;
        stable_sort(ord_[i],ord_[i]+v.L+1,[&](int a,int b){return abs(2*a-v.L)<abs(2*b-v.L);});
        for(int j=0;j<3;++j){
            int mx=0;if(target[j])for(int k=0;k<=v.L;++k)mx=max(mx,width_[g_][v.L][k][j]);
            remW[i][j]=remW[i+1][j]+mx;
        }
        for(int l=0;l<=18;++l){
            M vmask=0;for(int k=0;k<=min(l,v.L);++k)vmask|=rot(reach[i+1][l-k],(k*v.y)%18);
            reach[i][l]=vmask;
        }
    }
    return liftrec(0,18,0,0,0,0,0);
}
I directscore(const int *e){
    I a[19][18]={};a[0][0]=1;
    for(int y=0;y<18;++y)for(int k=0;k<e[y];++k)
        for(int j=18;j;--j)for(int t=0;t<18;++t)a[j][t]+=a[j-1][(t+18-y)%18];
    I s=0,total=0;for(int t=0;t<18;++t){s+=a[18][t]*weight(t);total+=a[18][t];}
    assert(total==ch[37][18]);return s;
}
I paritycases,paritylifts,mod3cases,closedfail,mod3lifts,partialtriple,skipcut[5];
int blockedstage;
bool refined(I S){
    for(int t:{2,3,4}){
        cut=t;prepare();if(occ.empty()){++skipcut[t];continue;}
        bool good=true;
        if(!parityok())for(int p=0;p<512&&good;++p){
            bool ok=false;for(auto &o:occ)if(!__builtin_parity(unsigned(p&o.par))){ok=true;break;}
            if(ok)continue;
            ++paritycases;cells(2,p,-1,0);
            if(lift())++paritylifts;else {good=false;blockedstage=2;}
        }
        if(!good)continue;
        bool full=true;for(int i=0;i<9;++i)if(C[i]<cut&&C[i]>1)full=false;
        for(int ex=-1;ex<9&&good;++ex){
            if(ex>=0&&C[ex]<cut)continue;
            for(int b=(ex<0?0:1);b<=(ex<0?0:C[ex]/2)&&good;++b){
                W bad[35];if(!bad3(ex,b,bad))continue;
                for(int j=0;j<35&&good;++j)for(W v=bad[j];v&&good;v&=v-1){
                    int label=64*j+__builtin_ctzll(v);
                    ++mod3cases;cells(3,label,ex,b);
                    if(full){
                        I H=S;
                        for(int a:{1,2}){
                            int e[18]={};for(int l=0;l<nc;++l)e[(cell[l].y+6*a*cell[l].r)%18]+=cell[l].L;
                            H+=directscore(e);
                        }
                        if(H>0||H<3*S){++closedfail;continue;}
                    }else ++partialtriple;
                    if(lift())++mod3lifts;else{good=false;blockedstage=3;}
                }
            }
        }
        if(good)return true;
    }
    return false;
}
I neg_,eq_,fast,extra,unresolved,blocks[4];FILE*out;
void record(I s){
    if(s>0||*max_element(c,c+18)!=cap)return;
    for(auto&p:stab)for(int i=0;i<18;++i){if(c[p[i]]<c[i])return;if(c[p[i]]>c[i])break;}
    if(s<0)++neg_;else ++eq_;
    int n=0;for(int y=0;y<18;++y)if(c[y]){yl[n]=y;C[n++]=c[y];}
    int t=1;while(t<9&&(yl[t]-yl[0])%3==0)++t;assert(t<9);
    int p=1;for(int i=0;i<9;++i){power_[i]=0;if(i!=0&&i!=t){power_[i]=p;p*=3;}}
    if(quick()){++fast;return;}
    assert(s==directscore(c));blockedstage=1;
    if(refined(s)){++extra;return;}
    ++unresolved;++blocks[blockedstage];
    for(int v:c)fputc('0'+v,out);fputc('\n',out);
}
void dfs(const DP& d,int i,int q,int sum,M p){
    p&=rot(tail[i][q],sum);if(!p)return;
    if(i==7){
        int y=Y[7],z=Y[8];
        for(int a=max(0,q-cap+1);a<=min(q,cap-1);++a){
            int b=q-a;if(!(p>>((sum+a*y+b*z)%18)&1))continue;
            I s=0;for(int j=0;j<=a;++j)for(int k=0;k<=b;++k)
                s+=ch[a][j]*ch[b][k]*d.f[18-j-k][(j*y+k*z)%18];
            c[y]=1+a;c[z]=1+b;record(s);
        }
        c[y]=c[z]=1;return;
    }
    if(i>=2&&q<=21&&!(p=bound_(d,q,p)))return;
    int y=Y[i];DP work=d;
    for(int a=0;a<=min(cap-1,q);++a){
        if(q-a<=(8-i)*(cap-1)){c[y]=1+a;dfs(work,i+1,q-a,(sum+a*y)%18,p);}
        if(a<min(cap-1,q))add(work,y,38-q+a);
    }
    c[y]=1;
}
void run(int mask){
    stab.clear();fill(c,c+18,0);
    for(int u:U)for(int t=0;t<18;++t){
        int m=0;array<int,18> p;
        for(int i=0;i<18;++i){p[i]=(u*i+t)%18;if(mask>>i&1)m|=1<<p[i];}
        if(m==mask)stab.push_back(p);
    }
    DP d={};for(int t=0;t<18;++t)d.f[0][t]=weight(t);
    int n=0,s=0;
    for(int i=0;i<18;++i){int y=7*i%18;if(mask>>y&1){Y[n++]=y;c[y]=1;add(d,y,n);s+=y;}}
    for(auto &a:tail)fill(a,a+29,0);tail[9][0]=1;
    for(int i=8;i>=0;--i)for(int q=0;q<=28;++q)for(int a=0;a<cap&&a<=q;++a)
        tail[i][q]|=rot(tail[i+1][q-a],a*Y[i]%18);
    dfs(d,0,28,s%18,ALL);
}
int main(int argc,char**argv){
    init();out=fopen(argv[1],"wb");assert(out);
    vector<char>seen(1<<18);vector<int> reps;
    for(int m=0;m<1<<18;++m)if(!seen[m]&&__builtin_popcount(unsigned(m))==9){
        reps.push_back(m);for(int u:U){M v=0;for(int i=0;i<18;++i)if(m>>i&1)v|=1u<<(u*i%18);
            for(int t=0;t<18;++t)seen[rot(v,t)]=1;}
    }
    assert(reps.size()==471&&count(seen.begin(),seen.end(),1)==48620);
    for(cap=5;cap<=6;++cap){
        neg_=eq_=fast=extra=unresolved=paritycases=paritylifts=mod3cases=closedfail=mod3lifts=partialtriple=0;
        fill(blocks,blocks+4,0);fill(skipcut,skipcut+5,0);
        for(sid=0;sid<471;++sid)run(reps[sid]);
        printf("max=%d negative=%lld equality=%lld original_row_exclusions=%lld additional_exclusions=%lld unresolved=%lld unresolved_stages=%lld,%lld,%lld\n",
            cap,(long long)neg_,(long long)eq_,(long long)fast,(long long)extra,(long long)unresolved,
            (long long)blocks[1],(long long)blocks[2],(long long)blocks[3]);
        printf("refinement case visits: parity=%lld C9_forced=%lld mod3=%lld closed_triple_reject=%lld C6_forced=%lld incomplete_triples_skipped=%lld no_occupancy_at_cutoffs_2_3_4=%lld,%lld,%lld\n",
            (long long)paritycases,(long long)paritylifts,(long long)mod3cases,(long long)closedfail,
            (long long)mod3lifts,(long long)partialtriple,(long long)skipcut[2],(long long)skipcut[3],(long long)skipcut[4]);
        fflush(stdout);
        assert(!eq_&&neg_==(cap==5?1290:120790)&&fast==(cap==5?1289:120324));
    }
    assert(fclose(out)==0);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"a.cpp").write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-std=c++17",str(p/"a.cpp"),"-o",str(p/"a")],check=True)
    subprocess.run([str(p/"a"),str(p/"remaining")],check=True,timeout=270)
    data=(p/"remaining").read_bytes()
    if data:
        print("remaining profiles (zlib, Base85):",base64.b85encode(zlib.compress(data,9)).decode())
```
