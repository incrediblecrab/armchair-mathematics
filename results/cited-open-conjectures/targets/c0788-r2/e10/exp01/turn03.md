```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Rebuild in this run: no files from an earlier sandbox are needed.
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
I C[34][34], offset;
F factor[33][17];
int mn[17][17][4], moduli[]={2,4,8,16};
H h{};
B base{};
vector<int> rs, counts;
vector<pair<int,int>> stab;
P low[9], high[9];
struct Stat {
    I bases=0, cuts=0, neg=0, eq=0, impossible=0, open=0, nowit=0;
    I splits=0, chains=0, chainH=0, maxwit=0, noM1=0;
} st[9];
map<H,I> memo;
int support;
auto beginTime=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-beginTime).count();}
void report(bool done){
    auto z=st[support];
    cout<<(done?"EXHAUSTIVE":"PARTIAL")<<" mod8_support="<<support<<" coarse_orbits="<<z.bases
        <<" positive_cuts="<<z.cuts<<" negative_orbits="<<z.neg<<" equality_orbits="<<z.eq
        <<" Kneser_or_parity_contradiction="<<z.impossible<<" parity_consistent_profiles="<<z.open
        <<" of_which_no_qualifying_occupancy="<<z.nowit<<" longest_contradiction_witness_count="<<z.maxwit
        <<" parity_splits_passing_equations="<<z.splits<<" M1_chain_splits="<<z.chains
        <<" M1_chain_profiles="<<z.chainH<<" profiles_M1_deferred="<<z.noM1<<" time="<<secs()<<endl;
}
void init(){
    C[0][0]=1;
    for(int n=1;n<=33;n++)for(int k=0;k<=n;k++)
        C[n][k]=(k?C[n-1][k-1]:0)+C[n-1][k];
    assert(C[33][16]==T);
    for(int c=1;c<=32;c++)for(int u=max(0,c-16);u<=min(c,16);u++)
        for(int k=0;k<=min(16,c);k++)for(int j=0;j<=min(k,c-u);j++)
            factor[c][u][k]+=(j&1?-1:1)*C[c-u][j]*C[u][k-j];
    for(auto &a:mn)for(auto &b:a)for(int &v:b)v=17;
    vector<array<uint16_t,17>> dp(65536);
    dp[0][0]=1;
    for(unsigned m=0;m<65536;m++){
        int c=__builtin_popcount(m);
        if(m){
            int r=__builtin_ctz(m);
            auto &p=dp[m&(m-1)];
            for(int k=0;k<=c;k++){
                unsigned v=k?p[k-1]:0;
                dp[m][k]=p[k]|(v<<r)|(v>>(16-r));
            }
        }
        for(int k=0;k<=c;k++){
            unsigned s=dp[m][k];
            for(int i=3;i>=0;i--){
                int d=moduli[i];
                s=(s|(s>>d))&((1u<<d)-1);
                mn[c][k][i]=min(mn[c][k][i],__builtin_popcount(s));
            }
        }
    }
}
I score(const H &q){
    I dp[17][16]{};dp[0][0]=1;
    for(int r=0;r<16;r++)for(int a=0;a<q[r];a++)for(int k=16;k;k--)
        for(int s=0;s<16;s++) dp[k][(s+r)&15]+=dp[k-1][s];
    I p=dp[16][0],p8=p+dp[16][8],p4=p8+dp[16][4]+dp[16][12],p2=p4;
    for(int s=2;s<16;s+=4)p2+=dp[16][s];
    return 192*p-48*p8-12*p4-3*p2-T;
}
struct Sys{
    uint64_t piv[32]{};
    bool add(uint64_t a){
        while(uint32_t(a)){
            int i=__builtin_ctz(uint32_t(a));
            if(!piv[i]){piv[i]=a;return true;}
            a^=piv[i];
        }
        return !a;
    }
    bool accepts(uint32_t a)const{
        for(auto p:piv)if(p && __builtin_parity(uint32_t(p)&a)!=int(p>>32))return false;
        return true;
    }
};
constexpr uint64_t rhs=1ULL<<32;
struct Check{
    int n=0,c[16],y[16],tail[17]{},pick[16]{},mono=0,wit=0;
    Sys sys;
    Check(){
        vector<pair<int,int>> rows;
        for(int r=0;r<16;r++)if(h[r])rows.emplace_back(h[r],r);
        sort(rows.rbegin(),rows.rend());n=rows.size();
        for(int j=n-1;j>=0;j--){
            c[j]=rows[j].first;y[j]=rows[j].second;tail[j]=tail[j+1]+c[j];
            if(c[j]==16)sys.add(1ULL<<(16+y[j]));
        }
    }
    bool occ(int j,int k,int s,int g4,int g8,int g16){
        if(!k){
            if((s&15)||g4<3||g8<7||g16<15)return true;
            wit++;
            // All proper stabilizers except index 2 are excluded by Kneser.
            // Avoidance requires every selection in this occupancy to be odd.
            uint64_t eq=rhs;
            for(int i=0;i<j;i++)if(pick[i]){
                int r=y[i],a=pick[i];
                if(a==c[i])eq^=1ULL<<(16+r);
                else{
                    if(c[i]>8)return false;
                    if(!(mono&(1<<r))){
                        mono|=1<<r;
                        if(!sys.add((1ULL<<(16+r))^(uint64_t(c[i]&1)<<r)))return false;
                    }
                    if(a&1)eq^=1ULL<<r;
                }
            }
            return sys.add(eq);
        }
        if(k>tail[j])return true;
        int l=max(0,k-tail[j+1]),u=min(k,c[j]),mid=(l+u)/2;
        for(int i=0;i<=u-l;i++){
            int a=mid+i;if(a>u)a=l+a-u-1;
            pick[j]=a;auto &v=mn[c[j]][a];
            if(!occ(j+1,k-a,s+a*y[j],g4+v[1]-1,g8+v[2]-1,g16+v[3]-1))return false;
        }
        return true;
    }
    H e{};
    bool hit=false;
    void refine(int j,uint32_t bits,I s){
        auto &z=st[support];
        if(j==n){
            if(!sys.accepts(bits))return;
            z.splits++;
            H q{};
            for(int r=0;r<16;r++)q[r]=h[r]-e[r]+e[r^8];
            auto it=memo.find(q);
            I sp;
            if(it!=memo.end())sp=it->second;
            else{
                sp=score(q);
                if(memo.size()>=100000)memo.clear();
                memo.emplace(q,sp);
            }
            if(s>sp || s+sp>0)return;
            if(z.chains<3){
                cout<<"M1 sample h / odd counts / two scores:";
                for(int v:h)cout<<" "<<v;cout<<" /";
                for(int v:e)cout<<" "<<v;cout<<" / "<<s<<" "<<sp<<endl;
            }
            z.chains++;hit=true;
            return;
        }
        int r=y[j],v=c[j];
        for(int a=max(0,v-8);a<=min(8,v);a++){
            bool m=(mono>>r)&1;
            if(m && a && a!=v)continue;
            uint32_t b=bits|(uint32_t(a&1)<<(16+r));
            if(m && a)b|=1u<<r;
            e[r]=a;refine(j+1,b,s);
        }
    }
};
void leaf(I s){
    for(auto [a,b]:stab){
        H q{};
        for(int y=0;y<16;y++)q[(a*y+b)&15]=h[y];
        if(q<h)return;
    }
    auto &z=st[support];
    if(z.neg+z.eq<8)assert(score(h)==s);
    if(s<0)z.neg++;else{assert(!s);z.eq++;}
    Check p;
    if(!p.occ(0,16,0,0,0,0)){
        z.impossible++;z.maxwit=max(z.maxwit,I(p.wit));return;
    }
    z.open++;if(!p.wit)z.nowit++;
    I cost=1;
    for(int i=0;i<p.n;i++){
        int c=p.c[i];
        cost*=((p.mono>>p.y[i])&1)?2:min(c,16-c)+1;
    }
    if(cost>100000 || z.splits>1500000){
        if(!z.noM1){cout<<"first deferred h:";for(int a:h)cout<<" "<<a;cout<<" M0="<<s<<endl;}
        z.noM1++;return;
    }
    p.refine(0,0,s);z.chainH+=p.hit;
}
void visit(int i,const P &p){
    auto &z=st[support];I bound=0;
    for(int k=0;k<=16;k++)for(int s=0;s<8;s++){
        I v=s?-p[k][s]:p[k][s];
        bound+=v*(v<0?high[i]:low[i])[16-k][(-s)&7];
    }
    if(96*bound+offset>0){z.cuts++;return;}
    int r=rs[i],c=counts[i],km=min(c,16),l=max(0,c-16),u=min(c,16);
    if(i+1==support){
        F weights{};
        for(int a=0;a<=km;a++){
            int t=r*a,j=(-t)&7;
            weights[a]=((j+t)&8)?-p[16-a][j]:p[16-a][j];
        }
        for(int a=l;a<=u;a++){
            I d=0;for(int k=0;k<=km;k++)d+=weights[k]*factor[c][a][k];
            I s=96*d+offset;
            if(s>0){z.cuts++;continue;}
            h[r]=a;h[r+8]=c-a;leaf(s);
        }
    }else{
        for(int a=l;a<=u;a++){
            h[r]=a;h[r+8]=c-a;P q{};
            for(int j=0;j<=km;j++)if(I f=factor[c][a][j])
                for(int k=0;k+j<=16;k++)for(int s=0;s<8;s++){
                    int t=s+r*j;
                    q[k+j][t&7]+=((t&8)?-f:f)*p[k][s];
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
    auto &z=st[support];z.bases++;
    if(z.bases%32==0 && secs()>258){report(false);exit(0);}
    rs.clear();counts.clear();
    for(int r=0;r<8;r++)if(base[r])rs.push_back(r);
    sort(rs.begin(),rs.end(),[](int a,int b){return base[a]>base[b];});
    P dp{};dp[0][0]=1;
    for(int r:rs){
        int c=base[r];counts.push_back(c);
        for(int j=0;j<c;j++)for(int k=16;k;k--)for(int s=0;s<8;s++)
            dp[k][(s+r)&7]+=dp[k-1][s];
    }
    I p8=dp[16][0],p4=p8+dp[16][4],p2=p4+dp[16][2]+dp[16][6];
    offset=48*p8-12*p4-3*p2-T;
    P one{};one[0][0]=1;low[support]=high[support]=one;
    for(int i=support-1;i>=0;i--){
        int r=rs[i],c=counts[i],l=max(0,c-16),u=min(c,16);
        for(int a=l;a<=u;a++){
            P lo{},hi{};
            for(int j=0;j<=min(16,c);j++)if(I f=factor[c][a][j])
                for(int k=0;k+j<=16;k++)for(int s=0;s<8;s++){
                    int t=s+r*j;I v=(t&8)?-f:f;
                    lo[k+j][t&7]+=v*(v<0?high[i+1]:low[i+1])[k][s];
                    hi[k+j][t&7]+=v*(v<0?low[i+1]:high[i+1])[k][s];
                }
            for(int k=0;k<=16;k++)for(int s=0;s<8;s++){
                if(a==l || lo[k][s]<low[i][k][s])low[i][k][s]=lo[k][s];
                if(a==l || hi[k][s]>high[i][k][s])high[i][k][s]=hi[k][s];
            }
        }
    }
    visit(0,one);
}
void gen(int i,int rem,int nz){
    if(nz>support || nz+8-i<support || rem<support-nz || rem>32*(support-nz))return;
    if(i==8){if(!rem && nz==support)process();return;}
    for(int a=0;a<=min(rem,32);a++){base[i]=a;gen(i+1,rem-a,nz+(a!=0));}
}
int main(){
    init();
    for(support=2;support<=5;support++){
        gen(0,33,0);report(true);
        if(support==2)assert(st[2].neg==215 && !st[2].eq);
        if(support==3)assert(st[3].neg==37887 && !st[3].eq);
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    w = Path(d)
    (w/"s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(w/"s.cpp"), "-o", str(w/"s")], check=True)
    subprocess.run([str(w/"s")], check=True, timeout=278)
```
