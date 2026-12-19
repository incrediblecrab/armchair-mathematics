```python
import base64
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

# Only support 8 remains. Rebuild that tranche, finish M1, then apply the
# parity-slice test again *inside each (height, horizontal parity) cell*.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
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
auto start=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}

template<int D> struct Table {
    static constexpr int M=16/D,K=1<<(M/2+1);
    using G=array<unsigned char,6>;
    G g[M+1][K][M+1];
    int dom[M+1]{},mono[M+1]{};
    void init(){
        for(int c=0;c<=M;c++){
            for(int a=max(0,c-M/2);a<=min(c,M/2);a++)dom[c]|=1<<a;
            mono[c]=dom[c]&(1|(1<<c));
            for(auto &b:g[c])for(auto &u:b)u.fill(32);
        }
        vector<array<uint16_t,M+1>> dp(1<<M);
        dp[0][0]=1;
        for(unsigned mask=0;mask<(1u<<M);mask++){
            int c=__builtin_popcount(mask),a=__builtin_popcount(mask&0xaaaa);
            if(mask){
                int r=__builtin_ctz(mask);auto &p=dp[mask&(mask-1)];
                for(int k=0;k<=c;k++){
                    unsigned v=k?p[k-1]:0;
                    dp[mask][k]=(p[k]|(v<<r)|(v>>(M-r)))&((1u<<M)-1);
                }
            }
            for(int k=0;k<=c;k++){
                unsigned v=dp[mask][k];auto &u=g[c][1<<a][k];
                for(int j=2;j>=0;j--){
                    int m=4<<j;
                    if(m>M){u[j]=u[j+3]=0;continue;}
                    v=(v|(v>>m))&((1u<<m)-1);
                    int t=__builtin_popcount(v),e=__builtin_popcount(v&0x5555),o=t-e;
                    u[j]=min<int>(u[j],t-1);
                    u[j+3]=min<int>(u[j+3],(e && o?min(e,o):t)-1);
                }
            }
        }
        for(int c=1;c<=M;c++)for(int d=1;d<K;d++)if(d&(d-1)){
            int b=d&-d;
            for(int k=0;k<=c;k++)for(int j=0;j<6;j++)
                g[c][d][k][j]=min(g[c][b][k][j],g[c][d-b][k][j]);
        }
    }
};
template<int D> Table<D> tab;
template<int D> using Profile=array<int,16*D>;

template<int D> struct Rows{
    static constexpr int L=D==1?16:D==2?32:33;
    using W=conditional_t<D==1,uint64_t,__uint128_t>;
    static constexpr W rhs=W(1)<<(2*L);
    struct Lin{
        W piv[2*L]{};
        static int first(W a){
            if constexpr(D==1)return __builtin_ctzll(a);
            else return uint64_t(a)?__builtin_ctzll(uint64_t(a)):64+__builtin_ctzll(uint64_t(a>>64));
        }
        bool add(W a){
            while(a&(rhs-1)){
                int i=first(a);
                if(!piv[i]){piv[i]=a;return true;}a^=piv[i];
            }
            return !a;
        }
        int implied(W a)const{
            while(a&(rhs-1)){
                int i=first(a);
                if(!piv[i])return -1;
                a^=piv[i];
            }
            return a!=0;
        }
    };
    int n=0,c[L],site[L],tail[L+1]{},pick[L]{};
    explicit Rows(const Profile<D>&p){
        vector<pair<int,int>> v;
        for(int i=0;i<16*D;i++)if(p[i])v.emplace_back(p[i],i);
        sort(v.rbegin(),v.rend());n=v.size();assert(n<=L);
        for(int i=n-1;i>=0;i--){
            c[i]=v[i].first;site[i]=v[i].second;tail[i]=tail[i+1]+c[i];
        }
    }
    bool check(Profile<D>&ds){
        auto &tb=tab<D>;Lin sys;bool must[L]{};
        for(int i=0;i<n;i++){
            int d=ds[site[i]],v=c[i];W b=W(1)<<i,t=W(1)<<(L+i);
            assert(d && !(d&~tb.dom[v]));
            if(!(d&0x155)||!(d&0xaa))if(!sys.add(t^((d&0x155)?0:rhs)))return false;
            if(!(d&~tb.mono[v])){
                must[i]=true;
                if(!sys.add(t^((v&1)?b:0)))return false;
                if(!(d&(d-1)))if(!sys.add(b^((d&1)?0:rhs)))return false;
            }
        }
        auto occ=[&](auto &&self,int j,int k,int sy,int sx,int a,int b,int c0,int e,int f,int g)->bool{
            if(!k){
                if((sy&15)||(sx&(D-1)))return true;
                if(!((a>=3&&(D>=4||b>=7)&&(D>=2||c0>=15))||
                     (e>=1&&(D>=4||f>=3)&&(D>=2||g>=7))))return true;
                // x=r+D*t: the carry from the known r's changes the required
                // bit. The parity of sum(t) must differ from (sum(r)/D) mod 2.
                W eq=((sx/D)&1)?0:rhs;
                for(int i=0;i<j;i++)if(int u=pick[i]){
                    W bit=W(1)<<i,total=W(1)<<(L+i);
                    if(u==c[i])eq^=total;
                    else{
                        if(!(ds[site[i]]&tb.mono[c[i]]))return false;
                        if(!must[i]){
                            must[i]=true;
                            if(!sys.add(total^((c[i]&1)?bit:0)))return false;
                        }
                        if(u&1)eq^=bit;
                    }
                }
                return sys.add(eq);
            }
            if(k>tail[j])return true;
            int v=c[j],site0=site[j],l=max(0,k-tail[j+1]),u=min(k,v),mid=(l+u)/2;
            auto &gg=tb.g[v][ds[site0]];
            for(int t=0;t<=u-l;t++){
                int m=mid+t;if(m>u)m=l+m-u-1;
                pick[j]=m;auto &w=gg[m];
                if(!self(self,j+1,k-m,sy+m*(site0/D),sx+m*(site0%D),
                         a+w[0],b+w[1],c0+w[2],e+w[3],f+w[4],g+w[5]))return false;
            }
            return true;
        };
        if(!occ(occ,0,16,0,0,0,0,0,0,0,0))return false;
        // Project the linear system onto each cell's two variables. This
        // removes impossible counts without enumerating assignments to bits.
        for(int i=0;i<n;i++){
            int &d=ds[site[i]],v=c[i];W b=W(1)<<i,t=W(1)<<(L+i);
            int total=sys.implied(t),bit=-1,both=-1;
            if(must[i]){d&=tb.mono[v];bit=sys.implied(b);both=sys.implied(t^b);}
            for(int q=d;q;q&=q-1){
                int a=__builtin_ctz(unsigned(q)),x=(a!=0),u=a&1;
                if((total>=0&&u!=total)||(must[i]&&((bit>=0&&x!=bit)||(both>=0&&(x^u)!=both))))
                    d^=1<<a;
            }
            if(!d)return false;
        }
        return true;
    }
    bool reduce(Profile<D>&ds){
        Profile<D> prev;
        do{prev=ds;if(!check(ds))return false;}while(prev!=ds);
        return true;
    }
};
template<int D> Profile<D> domains(const Profile<D>&p){
    Profile<D> d{};
    for(int i=0;i<16*D;i++)d[i]=tab<D>.dom[p[i]];
    return d;
}

I C[34][34],offset;
F fac[33][17];
B base{};H h{};
P lo[9],hi[9];
array<int,8> rs;
vector<pair<int,int>> stab;
struct Seed{H h,d;I s;};
vector<Seed> todo;
I bases=0,neg=0,eq=0;
I score(const H &q){
    I dp[17][16]{};dp[0][0]=1;
    for(int y=0;y<16;y++)for(int b=0;b<q[y];b++)
        for(int k=16;k;k--)for(int s=0;s<16;s++)dp[k][(s+y)&15]+=dp[k-1][s];
    I p=dp[16][0],p8=p+dp[16][8],p4=p8+dp[16][4]+dp[16][12],p2=p4;
    for(int s=2;s<16;s+=4)p2+=dp[16][s];
    return 192*p-48*p8-12*p4-3*p2-T;
}
void leaf(I s){
    for(auto [a,b]:stab){
        H q{};for(int y=0;y<16;y++)q[(a*y+b)&15]=h[y];
        if(q<h)return;
    }
    if(neg+eq<8)assert(score(h)==s);
    if(s<0)neg++;else{assert(!s);eq++;}
    auto d=domains<1>(h);Rows<1> row(h);
    if(row.reduce(d))todo.push_back({h,d,s});
}
void visit(int i,const P&p){
    I bound=0;
    for(int k=0;k<=16;k++)for(int s=0;s<8;s++){
        I v=s?-p[k][s]:p[k][s];
        bound+=v*(v<0?hi[i]:lo[i])[16-k][(-s)&7];
    }
    if(96*bound+offset>0)return;
    int r=rs[i],c=base[r],km=min(c,16),l=max(0,c-16),u=min(c,16);
    if(i==7){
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
    bases++;
    for(int j=0;j<8;j++)rs[j]=j;
    sort(rs.begin(),rs.end(),[](int a,int b){return base[a]>base[b];});
    P dp{};dp[0][0]=1;
    for(int r:rs)for(int j=0;j<base[r];j++)for(int k=16;k;k--)
        for(int s=0;s<8;s++)dp[k][(s+r)&7]+=dp[k-1][s];
    I p8=dp[16][0],p4=p8+dp[16][4],p2=p4+dp[16][2]+dp[16][6];
    offset=48*p8-12*p4-3*p2-T;
    P unit{};unit[0][0]=1;lo[8]=hi[8]=unit;
    for(int i=7;i>=0;i--){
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
                if(a==l||low[k][s]<lo[i][k][s])lo[i][k][s]=low[k][s];
                if(a==l||high[k][s]>hi[i][k][s])hi[i][k][s]=high[k][s];
            }
        }
    }
    visit(0,unit);
}
void gen(int i,int rem){
    if(i==8){if(!rem)process();return;}
    for(int a=1;a<=rem-(7-i);a++){base[i]=a;gen(i+1,rem-a);}
}

map<H,I> memo;
I cached(const H&q){
    auto it=memo.find(q);if(it!=memo.end())return it->second;
    if(memo.size()>100000)memo.clear();
    I s=score(q);memo.emplace(q,s);return s;
}
struct Pending2{Profile<2> p,d;I sum;};
vector<Pending2> pending;
I nodes[3]{},exact[3]{},chains[3]{},sib=0,root2=0,root4=0;
struct Deadline{};
template<int D,class Callback> void split(Rows<D>&row,const Profile<D>&p,Profile<D>d,
                                          bool checked,Callback &cb){
    if(!(++nodes[D]%128) && sec()>263)throw Deadline{};
    if(!checked&&!row.reduce(d))return;
    int r=-1,best=-1;
    for(int i=0;i<row.n;i++){
        int j=row.site[i],v=p[j],a=d[j],m=tab<D>.mono[v];
        if(!(a&(a-1)))continue;
        int pri=((a&m)&&(a&~m)?100:0)+v;
        if(pri>best){best=pri;r=j;}
    }
    if(r<0){
        Profile<2*D> q{};
        for(int j=0;j<16*D;j++){
            int u=__builtin_ctz(unsigned(d[j])),k=2*D*(j/D)+(j%D);
            q[k]=p[j]-u;q[k+D]=u;
        }
        exact[D]++;cb(q);return;
    }
    int a=d[r],m=a&tab<D>.mono[p[r]];
    if(m&&a!=m){
        d[r]=a^m;split(row,p,d,false,cb);
        d[r]=m;split(row,p,d,false,cb);
    }else for(int bits=a;bits;bits&=bits-1){
        d[r]=bits&-bits;split(row,p,d,false,cb);
    }
}
template<int D> H projected(const Profile<D>&p,int slope){
    H q{};
    for(int j=0;j<16*D;j++)q[((j/D)+slope*(j%D))&15]+=p[j];
    return q;
}
template<class A> void encode(ostream&o,const A&a){for(int v:a)o<<char('A'+v);}
int main(int argc,char**argv){
    tab<1>.init();tab<2>.init();tab<4>.init();
    C[0][0]=1;for(int n=1;n<=33;n++)for(int k=0;k<=n;k++)
        C[n][k]=(k?C[n-1][k-1]:0)+C[n-1][k];
    assert(C[33][16]==T);
    for(int c=1;c<=32;c++)for(int a=max(0,c-16);a<=min(16,c);a++)
        for(int k=0;k<=min(16,c);k++)for(int j=0;j<=min(k,c-a);j++)
            fac[c][a][k]+=(j&1?-1:1)*C[c-a][j]*C[a][k-j];
    gen(0,33);
    assert(bases==108732&&neg==2417887&&!eq);
    cout<<"M0 support 8: coarse="<<bases<<" negative="<<neg<<" equality="<<eq
        <<" open_after_linear_domain_propagation="<<todo.size()<<" seconds="<<sec()<<endl;
    ofstream left(argv[1]);
    size_t i=0;
    try{
        for(;i<todo.size();i++){
            const auto &t=todo[i];Rows<1> row(t.h);
            auto cb=[&](const Profile<2>&p){
                H q=projected<2>(p,8);I s=cached(q);
                if(t.s>s||t.s+s>0)return;
                chains[1]++;
                H d{};
                for(int y=0;y<16;y++)d[y]=1<<p[2*(y^8)+1];
                Rows<1> sibling(q);if(!sibling.reduce(d))return;
                sib++;
                auto dd=domains<2>(p);Rows<2> cells(p);
                if(cells.reduce(dd)){root2++;pending.push_back({p,dd,t.s+s});}
            };
            split(row,t.h,t.d,true,cb);
        }
    }catch(Deadline&){
        for(size_t j=i;j<todo.size();j++){
            left<<"H ";encode(left,todo[j].h);left<<" "<<todo[j].s<<"\n";
        }
    }
    cout<<"M1 completed="<<i<<"/"<<todo.size()<<" nodes="<<nodes[1]
        <<" exact_parity_splits="<<exact[1]<<" M1_chain="<<chains[1]
        <<" sibling_pass="<<sib<<" C8_cell_root_pass="<<root2<<" seconds="<<sec()<<endl;
    i=0;
    try{
        for(;i<pending.size();i++){
            const auto &t=pending[i];
            if(sec()>263)throw Deadline{};
            Rows<2> row(t.p);
            auto cb=[&](const Profile<4>&p){
                I s=cached(projected<4>(p,4))+cached(projected<4>(p,12));
                if(t.sum>s||t.sum+s>0)return;
                chains[2]++;
                auto dd=domains<4>(p);Rows<4> cells(p);
                if(cells.reduce(dd)){
                    root4++;left<<"Q ";encode(left,p);left<<" "<<t.sum+s<<"\n";
                }
            };
            split(row,t.p,t.d,true,cb);
        }
    }catch(Deadline&){
        for(size_t j=i;j<pending.size();j++){
            left<<"P ";encode(left,pending[j].p);left<<" "<<pending[j].sum<<"\n";
        }
    }
    cout<<"M2 completed="<<i<<"/"<<pending.size()<<" nodes="<<nodes[2]
        <<" exact_mod4_splits="<<exact[2]<<" M2_chain="<<chains[2]
        <<" C4_cell_root_pass="<<root4<<" seconds="<<sec()<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "s.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc, "-O3", "-std=c++17", str(p / "s.cpp"), "-o", str(p / "s")], check=True)
    subprocess.run([str(p / "s"), str(p / "left")], check=True, timeout=282)
    data = (p / "left").read_bytes()
    print("Unresolved records (H=height, P=x mod 2, Q=x mod 4):", data.count(b"\n"))
    if data:
        packed = base64.b85encode(zlib.compress(data, 9)).decode()
        if len(packed) <= 12000:
            print("zlib/base85 checkpoint; count character A means 0:", packed)
        else:
            print("first records:", data.splitlines()[:3], "compressed length:", len(packed))
```
