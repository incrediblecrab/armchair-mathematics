```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from math import comb

cpp = r'''
#include <gmpxx.h>
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <chrono>
#include <cmath>
#include <stdexcept>
using namespace std;
using Z=mpz_class; using V=array<Z,4>; using U=unsigned long; using K=array<U,4>;
using clock_t0=chrono::steady_clock;
auto tic=clock_t0::now();
double sec(){return chrono::duration<double>(clock_t0::now()-tic).count();}
struct Timeout{};
void tick(){if(sec()>245)throw Timeout{};}
struct B{array<V,4> h{};int d=0;};
void red1(V& x,const V& y,int i){
    if(x[i]>=0&&x[i]<y[i])return;
    Z q,r;mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x[i].get_mpz_t(),y[i].get_mpz_t());x[i]=move(r);
    for(int j=i+1;j<4;j++)mpz_submul(x[j].get_mpz_t(),q.get_mpz_t(),y[j].get_mpz_t());
}
void red(V& x,const B& h,int i=0){for(;i<h.d;i++)red1(x,h.h[i],i);}
void ins(B& h,V x){
    bool ch=false;
    for(int i=0;i<h.d;i++){
        V& y=h.h[i];red1(x,y,i);if(!x[i])continue;
        Z g,u,v;mpz_gcdext(g.get_mpz_t(),u.get_mpz_t(),v.get_mpz_t(),y[i].get_mpz_t(),x[i].get_mpz_t());
        Z a=y[i]/g,b=x[i]/g;V w{};
        for(int j=i;j<4;j++){w[j]=u*y[j]+v*x[j];x[j]=a*x[j]-b*y[j];}
        red(w,h,i+1);red(x,h,i+1);y=move(w);ch=true;
    }
    if(x!=V{}){
        if(h.d>=4||!x[h.d])throw runtime_error("pivot");
        if(x[h.d]<0)for(auto& t:x)t=-t;
        h.h[h.d++]=move(x);ch=true;
    }
    if(ch)for(int i=h.d-2;i>=0;i--)red(h.h[i],h,i+1);
}
Z dot(const V& a,const V& b){Z s;for(int j=0;j<4;j++)if(a[j])mpz_addmul(s.get_mpz_t(),a[j].get_mpz_t(),b[j].get_mpz_t());return s;}
struct Q{
    array<V,4> u{};V g{};K m{};int d=0;
    void init(const B& h,const B& k,int n){
        Z D=1;
        for(int j=0;j<4;j++){
            V v{};v[j]=D;D*=k.h[j][j];
            for(int i=j-1;i>=0;i--){
                Z z;for(int l=i+1;l<=j;l++)z-=k.h[i][l]*v[l];
                mpz_divexact(v[i].get_mpz_t(),z.get_mpz_t(),k.h[i][i].get_mpz_t());
            }
            Z gg=D;for(int i=0;i<=j;i++){Z z=dot(v,h.h[i]);mpz_gcd(gg.get_mpz_t(),gg.get_mpz_t(),z.get_mpz_t());}
            Z mm=D/gg;const U lim=(1UL<<61)-1;U mod=1;
            if(mm<=lim)mod=mm.get_ui();
            else for(U p=2;p<=U(n+4)&&p<=lim/mod;p++)
                while(p<=lim/mod&&mpz_divisible_ui_p(mm.get_mpz_t(),p)){
                    mpz_divexact_ui(mm.get_mpz_t(),mm.get_mpz_t(),p);mod*=p;
                }
            if(mod>1){
                Z denom=gg*mod;
                for(Z& t:v)mpz_fdiv_r(t.get_mpz_t(),t.get_mpz_t(),denom.get_mpz_t());
                u[d]=move(v);g[d]=move(gg);m[d++]=mod;
            }
        }
    }
    K enc(const V& x)const{
        K k{};for(int j=0;j<d;j++){Z s=dot(u[j],x);mpz_divexact(s.get_mpz_t(),s.get_mpz_t(),g[j].get_mpz_t());k[j]=mpz_fdiv_ui(s.get_mpz_t(),m[j]);}return k;
    }
    K add(K a,const K& b)const{for(int j=0;j<d;j++){a[j]+=b[j];if(a[j]>=m[j])a[j]-=m[j];}return a;}
    K neg(K a)const{for(int j=0;j<d;j++)if(a[j])a[j]=m[j]-a[j];return a;}
    U hash(const K& a)const{
        U h=a[0]+a[1]*0x9e3779b97f4a7c15UL+a[2]*0xbf58476d1ce4e5b9UL+a[3]*0x94d049bb133111ebUL;
        h=(h^(h>>30))*0xbf58476d1ce4e5b9UL;return h^(h>>32);
    }
};
bool prime(int p){if(p<2)return false;for(int k=2;k*k<=p;k++)if(p%k==0)return false;return true;}
struct St{Z b,h;};
int activeN,activeA,activeT;size_t activeBatch;
struct Search{
    int n,z,shift;Z base,goal=0,target=0,hit=0;
    vector<V> v;vector<Z> P;vector<B> H;vector<double> lg;vector<int> stops;vector<U> counts;
    void block(int a,int t){
        if(t!=z&&t-a>8){
            double best=-1e100;int mi=-1;
            for(int i=a+1;i<t;i++){
                if(i-a>21||H[i].d<4)continue;
                double gain=lg[i]-lg[a], bits=2*(i-a)-(a==0);
                if(t-a<=22&&(gain<bits+6||i-a>9||t-i<4))continue;
                double score=gain-bits-0.2*abs(2*i-a-t);
                if(score>best){best=score;mi=i;}
            }
            if(mi!=-1){block(a,mi);block(mi,t);return;}
        }
        stops.push_back(t);
    }
    Search(int N,bool pl):n(N),z(n/2+1),shift(n+3*(32-__builtin_clz(unsigned(n)))+4),
          base(Z(1)<<shift),v(n+1),P(n+1),H(z+1),lg(z+1){
        activeN=n;Z w=1;
        for(int k=0;k<=n;k++){
            v[k][0]=w;for(int j=1;j<4;j++)v[k][j]=v[k][j-1]*k;
            Z b=v[k][3];for(int j=2;j>=0;j--){b<<=shift;b+=v[k][j];}P[k]=b;
            if(pl&&k&&(k*k+3*k+7)%13<5){goal+=b;mpz_setbit(target.get_mpz_t(),k);}
            w=-w*(n-k)/(k+1);
        }
        for(int a=z-1;a>=0;a--){
            H[a]=H[a+1];ins(H[a],v[a]);if(n-a!=a)ins(H[a],v[n-a]);
            for(int j=0;j<H[a].d;j++){long e;double m=mpz_get_d_2exp(&e,H[a].h[j][j].get_mpz_t());lg[a]+=e+log2(m);}
        }
        stops={0};
        for(int a=1;a<z&&H[a].d==4;a++)
            if(n+1-2*stops.back()>20&&prime(n-a+1))block(stops.back(),a);
        while(n+1-2*stops.back()>36)block(stops.back(),stops.back()+8);
        stops.push_back(z);counts.resize(stops.size());
    }
    V unpack(Z x)const{
        V y{};for(int j=0;j<4;j++){
            mpz_fdiv_r_2exp(y[j].get_mpz_t(),x.get_mpz_t(),shift);
            if(mpz_tstbit(y[j].get_mpz_t(),shift-1))y[j]-=base;
            x-=y[j];x>>=shift;
        }if(x)throw runtime_error("packing overflow");return y;
    }
    void dfs(int depth,const vector<St>& fr){
        int a=stops[depth],t=stops[depth+1];bool final=t==z;
        auto mark=[&](){activeA=a;activeT=t;activeBatch=fr.size();tick();};mark();
        vector<int> ids;
        if(final){for(int k=a;k<=n-a;k++)if(k)ids.push_back(k);}
        else{for(int k=a;k<t;k++)if(k)ids.push_back(k);for(int k=n-t+1;k<=n-a;k++)ids.push_back(k);}
        int nb=ids.size(),fb=fr.size()>1?64-__builtin_clzll(fr.size()-1):0;
        int nr=min({22,nb,(nb+fb+1)/2}),nl=nb-nr;
        if(nl>23)throw runtime_error("oversize block");
        Q q;if(final){q.d=1;q.m[0]=(1UL<<61)-1;}else q.init(H[a],H[t],n);
        vector<K> pos,neg;
        for(int k:ids){K s{};if(final)s[0]=mpz_fdiv_ui(P[k].get_mpz_t(),q.m[0]);else s=q.enc(v[k]);pos.push_back(s);neg.push_back(q.neg(s));}
        unsigned R=1u<<nr,L=1u<<nl;
        vector<int> head(2*R,-1),chain(R);vector<U> hashes(R);K key{};
        for(unsigned r=0;r<R;r++){
            unsigned p=r^(r>>1);if(r){int b=__builtin_ctz(r);key=q.add(key,p&(1u<<b)?neg[nl+b]:pos[nl+b]);}
            U h=q.hash(key);unsigned idx=h&(2*R-1);hashes[p]=h;chain[p]=head[idx];head[idx]=p;
        }
        vector<vector<St>> pieces;
        for(int i=0;i<nb;i+=8){
            vector<St> ch(1u<<min(8,nb-i));for(unsigned p=1;p<ch.size();p++){
                int k=ids[i+__builtin_ctz(p)];ch[p]=ch[p&(p-1)];ch[p].b+=P[k];mpz_setbit(ch[p].h.get_mpz_t(),k);
            }pieces.push_back(move(ch));
        }
        vector<St> next;size_t iter=0;
        auto flush=[&](){if(!next.empty()){dfs(depth+1,next);next.clear();mark();}};
        for(auto& prev:fr){
            if(((iter++)&31)==0)mark();K k{};
            if(prev.b){if(final)k[0]=mpz_fdiv_ui(prev.b.get_mpz_t(),q.m[0]);else k=q.enc(unpack(prev.b));}
            for(unsigned l=0;l<L;l++){
                unsigned p=l^(l>>1);
                if(l){int b=__builtin_ctz(l);k=q.add(k,p&(1u<<b)?pos[b]:neg[b]);}
                U h=q.hash(k);for(int r=head[h&(2*R-1)];r>=0;r=chain[r])if(hashes[r]==h){
                    U pat=(U(r)<<nl)|p;St s=prev;
                    for(const auto& ch:pieces){const auto& y=ch[pat&255];s.b+=y.b;s.h|=y.h;pat>>=8;}
                    if(final){
                        if(s.b)continue;
                        counts[depth+1]++;
                        if(s.h&&(!target||s.h==target)){hit=move(s.h);return;}
                    }else{
                        if(s.b){V y=unpack(s.b);red(y,H[t]);if(y!=V{})continue;}
                        counts[depth+1]++;next.push_back(move(s));
                        if(next.size()==8192){flush();if(hit)return;}
                    }
                }
                if((l&1048575)==1048575)mark();
            }
        }
        if(!final)flush();
    }
    void run(){
        counts[0]=1;dfs(0,vector<St>{{-goal,0}});
        if(!target&&!hit&&counts.back()!=1)throw runtime_error("lost or duplicated zero profile");
    }
};
int main(){
    static_assert(sizeof(U)==8);
    try{
        for(int n:{14,52,109,449,790}){Search s(n,true);s.run();if(!s.hit)throw runtime_error("planted miss");}
        cout<<"Five planted exact targets recovered"<<endl;
        for(int n=1284;n<=2400;n++){
            Search s(n,false);s.run();
            if(s.hit){cout<<"HIT "<<n<<" "<<s.hit.get_str(16)<<endl;break;}
            auto it=max_element(s.counts.begin(),s.counts.end());
            cout<<"OK "<<n<<" "<<s.stops.size()-1<<" "<<*it<<" "<<s.stops[it-s.counts.begin()]<<" "<<sec()<<endl;
        }
    }catch(const Timeout&){cout<<"TIME "<<activeN<<" "<<activeA<<" -> "<<activeT<<" batch "<<activeBatch<<endl;}
}
'''
with TemporaryDirectory() as d:
    cc=Path(d)/"search.cc"; exe=Path(d)/"search"; cc.write_text(cpp)
    b=run(["g++","-std=c++17","-O3",str(cc),"-lgmpxx","-lgmp","-o",str(exe)],capture_output=True,text=True)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        try:
            r=run([str(exe)],capture_output=True,text=True,timeout=265)
            out=r.stdout
            if r.returncode: print("Executable exit",r.returncode,r.stderr[:1000])
        except TimeoutExpired as e:
            out=(e.stdout or b"").decode()
            print("External time limit")
        rows=[]
        for line in out.splitlines():
            if line.startswith("OK "):
                _,n,j,p,a,t=line.split();rows.append((int(n),int(j),int(p),int(a),float(t)))
            else: print(line)
            if line.startswith("HIT "):
                _,n,h=line.split();n=int(n);h=int(h,16)
                S=[k for k in range(n+1) if h>>k&1]
                M=tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
                assert S and 0 not in S and M==(0,0,0,0)
                print("Independent centered certificate:",n,S,M)
        if rows:
            print("Complete",rows[0][0],"through",rows[-1][0],"checkpoints",sum(x[1] for x in rows),
                  "greatest frontier (states,n,depth)",max((x[2],x[0],x[3]) for x in rows))
            t0=0;times=[]
            for n,j,p,a,t in rows:times.append((round(t-t0,3),n,p));t0=t
            print("Slowest (seconds,n,states):",sorted(times,reverse=True)[:5])
```
