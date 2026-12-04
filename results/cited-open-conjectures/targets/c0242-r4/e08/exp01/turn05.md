```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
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
using Z=mpz_class; using V=array<Z,4>; using U=uint64_t; using K=array<U,4>;
using Clock=chrono::steady_clock;
auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
void tick(){if(sec()>245)throw runtime_error("time");}
struct B{array<V,4> h{};int d=0;};
void red1(V& x,const V& h,int i){
    if(x[i]>=0&&x[i]<h[i])return;
    Z q,r;mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x[i].get_mpz_t(),h[i].get_mpz_t());
    x[i]=move(r);
    for(int j=i+1;j<4;j++)mpz_submul(x[j].get_mpz_t(),q.get_mpz_t(),h[j].get_mpz_t());
}
void red(V& x,const B& b,int s){for(int i=s;i<b.d;i++)red1(x,b.h[i],i);}
void ins(B& b,V x){
    bool ch=false;
    for(int i=0;i<b.d;i++){
        V& h=b.h[i];red1(x,h,i);if(x[i]==0)continue;
        Z g,u,v;mpz_gcdext(g.get_mpz_t(),u.get_mpz_t(),v.get_mpz_t(),h[i].get_mpz_t(),x[i].get_mpz_t());
        Z a=h[i]/g,c=x[i]/g;V y{};
        for(int j=i;j<4;j++){y[j]=u*h[j]+v*x[j];x[j]=a*x[j]-c*h[j];}
        red(y,b,i+1);red(x,b,i+1);h=move(y);ch=true;
    }
    if(x!=V{}){
        if(b.d>=4||x[b.d]==0)throw runtime_error("bad pivot");
        if(x[b.d]<0)for(auto& t:x)t=-t;
        b.h[b.d++]=move(x);ch=true;
    }
    if(ch)for(int i=b.d-2;i>=0;i--)red(b.h[i],b,i+1);
}
double ld(const B& b){
    double s=0;for(int i=0;i<b.d;i++){long e;double m=mpz_get_d_2exp(&e,b.h[i][i].get_mpz_t());s+=e+log2(m);}return s;
}
Z dot(const V& a,const V& b){
    Z z;for(int i=0;i<4;i++)if(a[i]!=0)mpz_addmul(z.get_mpz_t(),a[i].get_mpz_t(),b[i].get_mpz_t());return z;
}
struct Q{
    int d=0;V g{};array<V,4> u{};K m{};bool truncated=false;
    void init(const B& h,const B& k,int n){
        for(int j=0;j<4;j++){
            array<mpq_class,4> c{};Z den=1;
            for(int i=j;i>=0;i--){
                c[i]=int(i==j);for(int l=i+1;l<=j;l++)c[i]-=k.h[i][l]*c[l];
                c[i]/=k.h[i][i];mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),c[i].get_den_mpz_t());
            }
            V v{};for(int i=0;i<=j;i++)v[i]=(den/c[i].get_den())*c[i].get_num();
            Z gg=den;for(int i=0;i<=j;i++){Z t=dot(v,h.h[i]);mpz_gcd(gg.get_mpz_t(),gg.get_mpz_t(),t.get_mpz_t());}
            Z mm=den/gg;U lim=(1UL<<61)-1,s=1;
            if(mm<=lim)s=mm.get_ui();
            else{
                truncated=true;
                for(U p=2;p<=U(n+4)&&p<=lim/s;p++)while(p<=lim/s&&mpz_divisible_ui_p(mm.get_mpz_t(),p)){
                    mpz_divexact_ui(mm.get_mpz_t(),mm.get_mpz_t(),p);s*=p;
                }
            }
            if(s>1){u[d]=move(v);g[d]=move(gg);m[d++]=s;}
        }
    }
    K enc(const V& x)const{
        K k{};for(int i=0;i<d;i++){
            Z z=dot(u[i],x);
            mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),g[i].get_mpz_t());k[i]=mpz_fdiv_ui(z.get_mpz_t(),m[i]);
        }return k;
    }
    K add(K a,const K& b)const{
        for(int i=0;i<d;i++){a[i]+=b[i];if(a[i]>=m[i])a[i]-=m[i];}return a;
    }
    K neg(K a)const{for(int i=0;i<d;i++)if(a[i])a[i]=m[i]-a[i];return a;}
    U hash(const K& a)const{
        U h=0;
        for(int i=0;i<d;i++)h=(h^(a[i]+0x9e3779b97f4a7c15UL+(h<<6)+(h>>2)))*0xbf58476d1ce4e5b9UL;
        h^=h>>30;h*=0x94d049bb133111ebUL;return h^(h>>31);
    }
};
struct State{V x{}; Z mask;};
struct Step{int t,nr,nl;double score;};
struct Result{Z hit;int joins=0;unsigned peak=1;};
int curN,curA,curF;
Result scan(int n,int plant=0){
    int z=n/2+1;curN=n;curA=0;curF=1;
    vector<V> v(n+1);Z w=1;
    for(int i=0;i<=n;i++){
        v[i][0]=w;for(int j=1;j<4;j++)v[i][j]=v[i][j-1]*i;
        w=-w*(n-i)/(i+1);
    }
    vector<B> h(z+1);vector<double> lg(z+1);
    for(int a=z-1;a>=0;a--){
        h[a]=h[a+1];ins(h[a],v[a]);if(n-a!=a)ins(h[a],v[n-a]);lg[a]=ld(h[a]);
    }
    State init{};Z target=0;
    for(int i=1;plant&&i<=n;i++)if((i*i+3*i+7)%13<5){
        mpz_setbit(target.get_mpz_t(),i);for(int j=0;j<4;j++)init.x[j]-=v[i][j];
    }
    Result res;vector<State> fr{init};
    for(int a=0;a<z;){
        curA=a;curF=fr.size();tick();vector<Step> opt;
        auto propose=[&](int t,double gain){
            int nb=t==z?n+1-2*a:2*(t-a);if(!a)nb--;
            int fb=fr.size()>1?64-__builtin_clzll(fr.size()-1):0;
            int nr=min({22,nb,(nb+fb+1)/2}),nl=nb-nr;
            if(nl>23||fr.size()*(1ULL<<nl)>220000000ULL)return;
            opt.push_back({t,nr,nl,gain-nb});
        };
        if(n+1-2*a<=20)propose(z,1000);
        else{
            for(int t=a+1;t<=min(a+23,z-1)&&h[t].d==4;t++){
                double gain=round((lg[t]-lg[a])*1e6)/1e6;
                propose(t,gain);
                if(!opt.empty()&&opt.back().t==t&&opt.back().score>=3)break;
            }
        }
        sort(opt.begin(),opt.end(),[](auto p,auto q){return p.score!=q.score?p.score>q.score:p.t<q.t;});
        bool done=false;
        for(auto step:opt){
            int t=step.t,nr=step.nr,nl=step.nl;bool final=t==z;
            vector<int> ids;
            if(final){for(int i=a;i<=n-a;i++)if(i)ids.push_back(i);}
            else{for(int i=a;i<t;i++)if(i)ids.push_back(i);for(int i=n-t+1;i<=n-a;i++)ids.push_back(i);}
            Q q;
            if(final){q.d=1;q.m[0]=(1UL<<61)-1;q.g[0]=1;q.u[0]={1,37,1369,50653};}
            else q.init(h[a],h[t],n);
            vector<K> pos,neg;for(int i:ids){pos.push_back(q.enc(v[i]));neg.push_back(q.neg(pos.back()));}
            unsigned R=1u<<nr,L=1u<<nl,slots=2*R;
            vector<int> head(slots,-1),chain(R);
            vector<U> hash(R);
            K k{};
            for(unsigned r=0;r<R;r++){
                unsigned p=r^(r>>1);if(r){int b=__builtin_ctz(r);k=q.add(k,(p&(1u<<b))?neg[nl+b]:pos[nl+b]);}
                U key=q.hash(k);unsigned s=key&(slots-1);hash[p]=key;chain[p]=head[s];head[s]=p;
            }
            vector<vector<State>> pieces;
            for(unsigned i=0;i<ids.size();i+=8){
                unsigned nb=min<unsigned>(8,ids.size()-i);
                vector<State> s(1u<<nb);
                for(unsigned p=1;p<s.size();p++){
                    int id=ids[i+__builtin_ctz(p)];s[p]=s[p&(p-1)];
                    mpz_setbit(s[p].mask.get_mpz_t(),id);for(int j=0;j<4;j++)s[p].x[j]+=v[id][j];
                }
                pieces.push_back(move(s));
            }
            vector<State> next;bool cap=false;size_t iter=0;
            for(auto& prev:fr){
                if((iter++&63)==0)tick();K key=q.enc(prev.x);
                for(unsigned l=0;l<L;l++){
                    unsigned p=l^(l>>1);
                    if(l){int b=__builtin_ctz(l);key=q.add(key,(p&(1u<<b))?pos[b]:neg[b]);}
                    U hh=q.hash(key);
                    for(int r=head[hh&(slots-1)];r>=0;r=chain[r])if(hash[r]==hh){
                        U pat=(U(r)<<nl)|p;State st=prev;
                        for(auto& pc:pieces){
                            const auto& d=pc[pat&255];pat>>=8;
                            st.mask|=d.mask;for(int j=0;j<4;j++)st.x[j]+=d.x[j];
                        }
                        if(final){
                            if(st.x!=V{})continue;
                            if(st.mask!=0&&(!plant||st.mask==target)){res.hit=st.mask;return res;}
                        }else{
                            V x=st.x;red(x,h[t],0);if(x!=V{})continue;
                        }
                        if(next.size()>=150000){cap=true;break;}
                        next.push_back(move(st));
                    }
                    if(cap)break;
                    if((l&1048575)==1048575)tick();
                }
                if(cap)break;
            }
            if(cap)continue;
            if(next.empty())throw runtime_error("lost known feasible word");
            fr.swap(next);res.peak=max(res.peak,unsigned(fr.size()));res.joins++;
            a=t;done=true;break;
        }
        if(!done)throw runtime_error("no affordable join");
    }
    return res;
}
int main(){
    try{
        for(int n:{15,52,215,449})if(scan(n,1).hit==0)throw runtime_error("planted miss");
        cout<<"Four planted exact targets recovered"<<endl;
        int last=789,peak=0,pn=0,total=0;
        for(int n=790;n<=4096;n++){
            auto r=scan(n);
            if(r.hit!=0){cout<<"HIT "<<n<<" "<<r.hit.get_str(16)<<endl;return 0;}
            last=n;total+=r.joins;if(int(r.peak)>peak){peak=r.peak;pn=n;}
            cout<<"OK "<<last<<" "<<r.joins<<" "<<r.peak<<" "<<sec()<<"\n";
            if(n%32==0)cout.flush();
        }
    }catch(const exception& e){cout<<"STOP "<<curN<<" at "<<curA<<" states "<<curF<<" "<<e.what()<<" seconds "<<sec()<<endl;}
}
'''
with TemporaryDirectory() as d:
    src=Path(d)/"search.cc"; exe=Path(d)/"search"
    src.write_text(cpp)
    b=run(["g++","-O3","-std=c++17",str(src),"-lgmpxx","-lgmp","-o",str(exe)],capture_output=True,text=True)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        ans=run([str(exe)],stdout=PIPE,stderr=PIPE,text=True,timeout=265)
        rows=[]
        for line in ans.stdout.splitlines():
            if line.startswith("OK "):
                _,n,j,p,t=line.split();rows.append((int(n),int(j),int(p),float(t)))
            else: print(line)
            if line.startswith("HIT "):
                _,n,h=line.split();n=int(n);h=int(h,16)
                S=[k for k in range(n+1) if h>>k&1]
                M=tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
                assert S and 0 not in S and M==(0,0,0,0)
                print("Independent centered certificate:",n,S,M)
        if rows:
            print("Complete",rows[0][0],"through",rows[-1][0],"joins",sum(r[1] for r in rows),
                  "peak (states,n)",max((r[2],r[0]) for r in rows),"last elapsed",rows[-1][3])
        if ans.returncode: print("Executable failure",ans.returncode,ans.stderr[:1000])
```
