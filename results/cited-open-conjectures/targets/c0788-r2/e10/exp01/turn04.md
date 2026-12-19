```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Refine the nonpositive direction by horizontal parity. Besides ordinary
# Kneser bounds, use Kneser in C8 on each attainable parity slice of a
# restricted row sumset. This can prune whole intervals of parity splits.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using I=int64_t;
using H=array<int,16>;
using B=array<int,8>;
using F=array<I,17>;
using P=array<array<I,8>,17>;
constexpr I T=1166803110;
I C[34][34],offset;
F fac[33][17];
B base{};
H h{};
P lo[9],hi[9];
vector<int> rs;
vector<pair<int,int>> stab;
int support;
int dom[17],mon[17];
using G=array<unsigned char,6>;
G gain[17][512][17];
struct Stats {
    I bases=0,neg=0,eq=0,rootbad=0,open=0,started=0,finished=0,nodes=0,
      exact=0,chain=0,sibpass=0,left=0;
} z;
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
void report(const char *phase){
    cout<<phase<<" support="<<support<<" bases="<<z.bases<<" negative="<<z.neg<<" equality="<<z.eq
        <<" root_contradiction="<<z.rootbad<<" root_open="<<z.open
        <<" refinements_started="<<z.started<<" finished="<<z.finished<<" nodes="<<z.nodes
        <<" exact_parity_splits_passing_row_tests="<<z.exact<<" M1_chain_splits="<<z.chain
        <<" also_passing_sibling_row_tests="<<z.sibpass<<" finished_profiles_with_survivor="<<z.left
        <<" elapsed="<<sec()<<endl;
}
void clockcheck(){if(sec()>260){report("PARTIAL");exit(0);}}
void init(){
    C[0][0]=1;
    for(int n=1;n<=33;n++)for(int k=0;k<=n;k++)
        C[n][k]=(k?C[n-1][k-1]:0)+C[n-1][k];
    assert(C[33][16]==T);
    for(int c=1;c<=32;c++)for(int u=max(0,c-16);u<=min(c,16);u++)
        for(int k=0;k<=min(16,c);k++)for(int j=0;j<=min(k,c-u);j++)
            fac[c][u][k]+=(j&1?-1:1)*C[c-u][j]*C[u][k-j];
    for(int c=0;c<=16;c++){
        for(int a=max(0,c-8);a<=min(8,c);a++)dom[c]|=1<<a;
        mon[c]=dom[c]&(1|(1<<c));
        for(auto &b:gain[c])for(auto &v:b)v.fill(32);
    }
    vector<array<uint16_t,17>> dp(65536);
    dp[0][0]=1;
    for(unsigned m=0;m<65536;m++){
        int c=__builtin_popcount(m),a=__builtin_popcount(m&0xaaaa);
        if(m){
            int r=__builtin_ctz(m);
            auto &p=dp[m&(m-1)];
            for(int k=0;k<=c;k++){
                unsigned v=k?p[k-1]:0;
                dp[m][k]=p[k]|(v<<r)|(v>>(16-r));
            }
        }
        for(int k=0;k<=c;k++){
            unsigned s=dp[m][k];auto &g=gain[c][1<<a][k];
            for(int j=2;j>=0;j--){
                int d=4<<j;s=(s|(s>>d))&((1u<<d)-1);
                int t=__builtin_popcount(s),ev=__builtin_popcount(s&0x5555),od=t-ev;
                int slim=(od && ev)?min(od,ev):t;
                g[j]=min<int>(g[j],t-1);
                g[j+3]=min<int>(g[j+3],slim-1);
            }
        }
    }
    for(int c=1;c<=16;c++)for(int d=1;d<512;d++)if(d&(d-1)){
        int bit=d&-d;
        for(int k=0;k<=c;k++)for(int j=0;j<6;j++)
            gain[c][d][k][j]=min(gain[c][d-bit][k][j],gain[c][bit][k][j]);
    }
}
I score(const H &q){
    I dp[17][16]{};dp[0][0]=1;
    for(int y=0;y<16;y++)for(int b=0;b<q[y];b++)
        for(int k=16;k;k--)for(int s=0;s<16;s++)dp[k][(s+y)&15]+=dp[k-1][s];
    I p=dp[16][0],p8=p+dp[16][8],p4=p8+dp[16][4]+dp[16][12],p2=p4;
    for(int s=2;s<16;s+=4)p2+=dp[16][s];
    return 192*p-48*p8-12*p4-3*p2-T;
}
struct Lin {
    uint64_t piv[32]{};
    bool add(uint64_t a){
        while(uint32_t(a)){
            int j=__builtin_ctz(uint32_t(a));
            if(!piv[j]){piv[j]=a;return true;}a^=piv[j];
        }
        return !a;
    }
};
constexpr uint64_t one=1ULL<<32;
struct Rows {
    int n=0,c[16],y[16],tail[17]{},pick[16]{};
    explicit Rows(const H &p){
        vector<pair<int,int>> v;
        for(int r=0;r<16;r++)if(p[r])v.emplace_back(p[r],r);
        sort(v.rbegin(),v.rend());n=v.size();
        for(int j=n-1;j>=0;j--){
            c[j]=v[j].first;y[j]=v[j].second;tail[j]=tail[j+1]+c[j];
        }
    }
    bool check(H &D){
        Lin sys;int must=0;
        for(int i=0;i<n;i++){
            int r=y[i],d=D[r],v=c[i];
            assert(d && !(d&~dom[v]));
            if(!(d&0x155) || !(d&0x0aa))
                if(!sys.add((1ULL<<(16+r))^((d&0x155)?0:one)))return false;
            if(!(d&~mon[v])){
                must|=1<<r;
                if(!sys.add((1ULL<<(16+r))^(uint64_t(v&1)<<r)))return false;
                if(!(d&(d-1)))
                    if(!sys.add((1ULL<<r)^((d&1)?0:one)))return false;
            }
        }
        auto rec=[&](auto &&self,int j,int k,int s,int a,int b,int c0,int e,int f,int g)->bool{
            if(!k){
                if((s&15) || !((a>=3&&b>=7&&c0>=15)||(e>=1&&f>=3&&g>=7)))return true;
                // Either the whole sumset has stabilizer index <=2, or every
                // attainable total parity gives its entire coset by C8 Kneser.
                // Thus all partially used rows must be monochromatic and the
                // total parity must be odd.
                uint64_t eq=one;
                for(int i=0;i<j;i++)if(int u=pick[i]){
                    int r=y[i],v=c[i];
                    if(u==v)eq^=1ULL<<(16+r);
                    else{
                        if(!(D[r]&mon[v]))return false;
                        if(!(must&(1<<r))){
                            must|=1<<r;
                            if(!sys.add((1ULL<<(16+r))^(uint64_t(v&1)<<r)))return false;
                        }
                        if(u&1)eq^=1ULL<<r;
                    }
                }
                return sys.add(eq);
            }
            if(k>tail[j])return true;
            int v=c[j],r=y[j],l=max(0,k-tail[j+1]),u=min(k,v),mid=(l+u)/2;
            auto &tab=gain[v][D[r]];
            for(int t=0;t<=u-l;t++){
                int m=mid+t;if(m>u)m=l+m-u-1;
                pick[j]=m;auto &w=tab[m];
                if(!self(self,j+1,k-m,s+m*r,a+w[0],b+w[1],c0+w[2],e+w[3],f+w[4],g+w[5]))
                    return false;
            }
            return true;
        };
        if(!rec(rec,0,16,0,0,0,0,0,0,0))return false;
        for(int i=0;i<n;i++)if(must&(1<<y[i]))D[y[i]]&=mon[c[i]];
        return true;
    }
};
struct Work{H h,D;I s;};
vector<Work> todo;
map<H,I> memo;
bool refine(const H &p,Rows &rows,H D,I s){
    if(!(++z.nodes%256))clockcheck();
    H prev;
    do{
        prev=D;if(!rows.check(D))return false;
    }while(prev!=D);
    int best=-1,priority=-1;
    for(int i=0;i<rows.n;i++){
        int r=rows.y[i],v=p[r],d=D[r];
        if(!(d&(d-1)))continue;
        int pri=((d&mon[v])&&(d&~mon[v])?100:0)+v;
        if(pri>priority){priority=pri;best=r;}
    }
    if(best>=0){
        int r=best,d=D[r],m=d&mon[p[r]];bool hit=false;
        if(m && m!=d){
            D[r]=d^m;hit|=refine(p,rows,D,s);
            D[r]=m;hit|=refine(p,rows,D,s);
        }else for(int bits=d;bits;bits&=bits-1){
            D[r]=bits&-bits;hit|=refine(p,rows,D,s);
        }
        return hit;
    }
    z.exact++;
    H e{},q{},d2{};
    for(int r=0;r<16;r++)if(p[r])e[r]=__builtin_ctz(unsigned(D[r]));
    for(int r=0;r<16;r++){
        q[r]=p[r]-e[r]+e[r^8];d2[r]=1<<e[r^8];
        assert(q[r]>=0&&q[r]<=16);
    }
    auto it=memo.find(q);I s2;
    if(it!=memo.end())s2=it->second;
    else{if(memo.size()>=75000)memo.clear();s2=score(q);memo.emplace(q,s2);}
    if(s>s2 || s+s2>0)return false;
    z.chain++;
    Rows sib(q);
    if(!sib.check(d2))return false;
    if(z.sibpass<2){
        cout<<"surviving projection, h / odd counts / scores:";
        for(int a:p)cout<<" "<<a;cout<<" /";for(int a:e)cout<<" "<<a;
        cout<<" / "<<s<<" "<<s2<<endl;
    }
    z.sibpass++;return true;
}
void leaf(I s){
    for(auto [a,b]:stab){
        H q{};for(int y=0;y<16;y++)q[(a*y+b)&15]=h[y];
        if(q<h)return;
    }
    if(z.neg+z.eq<6)assert(score(h)==s);
    if(s<0)z.neg++;else{assert(!s);z.eq++;}
    H D{};for(int r=0;r<16;r++)D[r]=dom[h[r]];
    Rows rows(h);H prev;
    do{
        prev=D;
        if(!rows.check(D)){z.rootbad++;return;}
    }while(prev!=D);
    z.open++;todo.push_back({h,D,s});
}
void visit(int i,const P &p){
    I bound=0;
    for(int k=0;k<=16;k++)for(int s=0;s<8;s++){
        I v=s?-p[k][s]:p[k][s];
        bound+=v*(v<0?hi[i]:lo[i])[16-k][(-s)&7];
    }
    if(96*bound+offset>0)return;
    int r=rs[i],c=base[r],km=min(c,16),l=max(0,c-16),u=min(c,16);
    if(i+1==support){
        F weights{};
        for(int a=0;a<=km;a++){
            int t=r*a,j=(-t)&7;weights[a]=((j+t)&8)?-p[16-a][j]:p[16-a][j];
        }
        for(int a=l;a<=u;a++){
            I d=0;for(int k=0;k<=km;k++)d+=weights[k]*fac[c][a][k];
            I s=96*d+offset;if(s>0)continue;
            h[r]=a;h[r+8]=c-a;leaf(s);
        }
    }else{
        for(int a=l;a<=u;a++){
            h[r]=a;h[r+8]=c-a;P q{};
            for(int j=0;j<=km;j++)if(I f=fac[c][a][j])
                for(int k=0;k+j<=16;k++)for(int s=0;s<8;s++){
                    int t=s+r*j;q[k+j][t&7]+=((t&8)?-f:f)*p[k][s];
                }
            visit(i+1,q);
        }
    }
    h[r]=h[r+8]=0;
}
void process(){
    stab.clear();
    for(int a=1;a<16;a+=2)for(int b=0;b<16;b++){
        B q{};for(int r=0;r<8;r++)q[(a*r+b)&7]=base[r];
        if(q<base)return;
        if(q==base)stab.emplace_back(a,b);
    }
    if(!(++z.bases%32))clockcheck();
    rs.clear();for(int r=0;r<8;r++)if(base[r])rs.push_back(r);
    sort(rs.begin(),rs.end(),[](int a,int b){return base[a]>base[b];});
    P dp{};dp[0][0]=1;
    for(int r:rs)for(int j=0;j<base[r];j++)for(int k=16;k;k--)
        for(int s=0;s<8;s++)dp[k][(s+r)&7]+=dp[k-1][s];
    I p8=dp[16][0],p4=p8+dp[16][4],p2=p4+dp[16][2]+dp[16][6];
    offset=48*p8-12*p4-3*p2-T;
    P unit{};unit[0][0]=1;lo[support]=hi[support]=unit;
    for(int i=support-1;i>=0;i--){
        int r=rs[i],c=base[r],l=max(0,c-16),u=min(16,c);
        for(int a=l;a<=u;a++){
            P low{},high{};
            for(int j=0;j<=min(c,16);j++)if(I f=fac[c][a][j])
                for(int k=0;k+j<=16;k++)for(int s=0;s<8;s++){
                    int t=s+r*j;I v=(t&8)?-f:f;
                    low[k+j][t&7]+=v*(v<0?hi[i+1]:lo[i+1])[k][s];
                    high[k+j][t&7]+=v*(v<0?lo[i+1]:hi[i+1])[k][s];
                }
            for(int k=0;k<=16;k++)for(int s=0;s<8;s++){
                if(a==l || low[k][s]<lo[i][k][s])lo[i][k][s]=low[k][s];
                if(a==l || high[k][s]>hi[i][k][s])hi[i][k][s]=high[k][s];
            }
        }
    }
    visit(0,unit);
}
void gen(int i,int rem,int nz){
    if(nz>support || nz+8-i<support || rem<support-nz || rem>32*(support-nz))return;
    if(i==8){if(!rem&&nz==support)process();return;}
    for(int a=0;a<=min(rem,32);a++){base[i]=a;gen(i+1,rem-a,nz+(a!=0));}
}
int main(){
    init();
    for(support=4;support<=8;support++){
        z={};todo.clear();gen(0,33,0);report("COMPLETE_M0");
        if(support==4)assert(z.neg==522956 && !z.eq);
        if(support==5)assert(z.neg==1554971 && !z.eq);
        for(const auto &q:todo){
            z.started++;Rows rows(q.h);
            z.left+=refine(q.h,rows,q.D,q.s);
            z.finished++;
        }
        report("COMPLETE_M1");
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(p / "search.cpp"), "-o", str(p / "search")], check=True)
    subprocess.run([str(p / "search")], check=True, timeout=278)
```
