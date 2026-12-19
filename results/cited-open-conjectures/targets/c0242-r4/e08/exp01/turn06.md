```python
from math import comb
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory

src = r'''
#include <gmpxx.h>
#include <array>
#include <vector>
#include <algorithm>
#include <cmath>
#include <chrono>
#include <iostream>
#include <stdexcept>
using namespace std;
using Z=mpz_class; using V=array<Z,4>; using U=unsigned long; using K=array<U,4>;
using clk=chrono::steady_clock;
auto started=clk::now();
double sec(){return chrono::duration<double>(clk::now()-started).count();}
void tick(){if(sec()>245)throw runtime_error("time");}
struct Basis{array<V,4> h{};int d=0;};
void red(V& x,const Basis& B,int from){
    for(int i=from;i<B.d;i++){
        const V& h=B.h[i];if(x[i]>=0&&x[i]<h[i])continue;
        Z q,r;mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x[i].get_mpz_t(),h[i].get_mpz_t());x[i]=move(r);
        for(int j=i+1;j<4;j++)mpz_submul(x[j].get_mpz_t(),q.get_mpz_t(),h[j].get_mpz_t());
    }
}
void ins(Basis& B,V x){
    bool ch=false;
    for(int i=0;i<B.d;i++){
        V& h=B.h[i]; if(x[i]==0)continue;
        Z q,r;mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x[i].get_mpz_t(),h[i].get_mpz_t());
        x[i]=move(r);if(q!=0)for(int j=i+1;j<4;j++)mpz_submul(x[j].get_mpz_t(),q.get_mpz_t(),h[j].get_mpz_t());
        if(x[i]==0)continue;
        Z g,u,v;mpz_gcdext(g.get_mpz_t(),u.get_mpz_t(),v.get_mpz_t(),h[i].get_mpz_t(),x[i].get_mpz_t());
        Z a=h[i]/g,b=x[i]/g;V y{};
        for(int j=i;j<4;j++){y[j]=u*h[j]+v*x[j];x[j]=a*x[j]-b*h[j];}
        red(y,B,i+1);red(x,B,i+1);h=move(y);ch=true;
    }
    if(x!=V{}){
        if(B.d>=4||x[B.d]==0)throw runtime_error("pivot");
        if(x[B.d]<0)for(auto& t:x)t=-t;
        B.h[B.d++]=move(x);ch=true;
    }
    if(ch)for(int i=B.d-2;i>=0;i--)red(B.h[i],B,i+1);
}
Z dot(const V& a,const V& b){
    Z z;for(int i=0;i<4;i++)if(a[i]!=0)mpz_addmul(z.get_mpz_t(),a[i].get_mpz_t(),b[i].get_mpz_t());return z;
}
struct Q{
    int d=0;array<V,4> u{};V g{};K mod{};bool truncated=false;
    void init(const Basis& A,const Basis& B,int n){
        for(int j=0;j<4;j++){
            array<mpq_class,4> c{};Z D=1;
            for(int i=j;i>=0;i--){
                c[i]=int(i==j);for(int l=i+1;l<=j;l++)c[i]-=B.h[i][l]*c[l];
                c[i]/=B.h[i][i];mpz_lcm(D.get_mpz_t(),D.get_mpz_t(),c[i].get_den_mpz_t());
            }
            V v{};for(int i=0;i<=j;i++)v[i]=(D/c[i].get_den())*c[i].get_num();
            Z gg=D;for(int i=0;i<=j;i++){Z z=dot(v,A.h[i]);mpz_gcd(gg.get_mpz_t(),gg.get_mpz_t(),z.get_mpz_t());}
            Z mm=D/gg;U lim=(1UL<<61)-1,m=1;
            if(mm<=lim)m=mm.get_ui();
            else{
                truncated=true;
                for(U p=2;p<=U(n+4)&&p<=lim/m;p++)
                    while(p<=lim/m&&mpz_divisible_ui_p(mm.get_mpz_t(),p)){
                        mpz_divexact_ui(mm.get_mpz_t(),mm.get_mpz_t(),p);m*=p;
                    }
            }
            if(m>1){u[d]=move(v);g[d]=move(gg);mod[d++]=m;}
        }
    }
    K enc(const V& x)const{
        K k{};for(int i=0;i<d;i++){Z z=dot(u[i],x);mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),g[i].get_mpz_t());k[i]=mpz_fdiv_ui(z.get_mpz_t(),mod[i]);}return k;
    }
    K add(K a,const K& b)const{
        for(int i=0;i<d;i++){a[i]+=b[i];if(a[i]>=mod[i])a[i]-=mod[i];}return a;
    }
    K neg(K a)const{for(int i=0;i<d;i++)if(a[i])a[i]=mod[i]-a[i];return a;}
    U hash(const K& a)const{
        U h=0;
        for(int i=0;i<d;i++)h=(h^(a[i]+0x9e3779b97f4a7c15UL+(h<<6)+(h>>2)))*0xbf58476d1ce4e5b9UL;
        h^=h>>30;h*=0x94d049bb133111ebUL;return h^(h>>31);
    }
};
struct State{Z b,mask;};
int curN,curA,curT;size_t curSize;
bool prime(int p){if(p<2)return false;for(int k=2;k*k<=p;k++)if(p%k==0)return false;return true;}
struct Search{
    int n,z,shift;Z base,target=0,goal=0,hit=0;
    vector<V> v;vector<Z> packed;vector<Basis> H;vector<int> stops;
    vector<U> count;size_t biggest=1;bool plant;
    Search(int n_,bool pl):n(n_),z(n/2+1),shift(n+3*(32-__builtin_clz(unsigned(n)))+4),
          base(Z(1)<<shift),v(n+1),packed(n+1),H(z+1),plant(pl){
        Z w=1;
        for(int k=0;k<=n;k++){
            v[k][0]=w;for(int j=1;j<4;j++)v[k][j]=v[k][j-1]*k;
            Z b=v[k][3];for(int j=2;j>=0;j--){b<<=shift;b+=v[k][j];}packed[k]=b;
            if(pl&&k&&(k*k+3*k+7)%13<5){goal+=b;mpz_setbit(target.get_mpz_t(),k);}
            w=-w*(n-k)/(k+1);
        }
        for(int a=z-1;a>=0;a--){H[a]=H[a+1];ins(H[a],v[a]);if(n-a!=a)ins(H[a],v[n-a]);}
        stops.push_back(0);
        // A prime p>n/2 first divides all four coordinates of every residual
        // column at depth n-p+1. Use that whole checkpoint instead of stopping
        // where merely one or two of the four divisibility tests become active.
        for(int a=1;a<z&&n+1-2*a>=4;a++)
            if(prime(n-a+1)&&n+1-2*stops.back()>20)stops.push_back(a);
        stops.push_back(z);
        for(size_t i=1;i<stops.size();i++)if(stops[i]-stops[i-1]>22){
            int a=stops[i-1],t=stops[i],mid=(a+t)/2;
            stops.insert(stops.begin()+i,mid);i--;
        }
        count.resize(stops.size());
    }
    V unpack(Z x)const{
        V y{};for(int j=0;j<4;j++){
            mpz_fdiv_r_2exp(y[j].get_mpz_t(),x.get_mpz_t(),shift);
            if(mpz_tstbit(y[j].get_mpz_t(),shift-1))y[j]-=base;
            x-=y[j];x>>=shift;
        }if(x!=0)throw runtime_error("packing overflow");return y;
    }
    void descend(int step,const vector<State>& fr){
        if(hit!=0||fr.empty())return;
        int a=stops[step],t=stops[step+1];bool final=t==z;
        auto mark=[&](){curN=n;curA=a;curT=t;curSize=fr.size();tick();};mark();
        vector<int> ids;
        if(final){for(int k=a;k<=n-a;k++)if(k)ids.push_back(k);}
        else{for(int k=a;k<t;k++)if(k)ids.push_back(k);for(int k=n-t+1;k<=n-a;k++)ids.push_back(k);}
        int nb=ids.size(),fb=fr.size()>1?64-__builtin_clzll(fr.size()-1):0;
        int nr=min({22,nb,(nb+fb+1)/2}),nl=nb-nr;
        if(nl>23)throw runtime_error("oversize block");
        Q q;if(!final)q.init(H[a],H[t],n);
        else{q.d=1;q.mod[0]=(1UL<<61)-1;}
        vector<K> pos,neg;
        for(int k:ids){
            K e{};if(final)e[0]=mpz_fdiv_ui(packed[k].get_mpz_t(),q.mod[0]);else e=q.enc(v[k]);
            pos.push_back(e);neg.push_back(q.neg(e));
        }
        unsigned R=1u<<nr,L=1u<<nl;
        vector<int> heads(2*R,-1),chain(R);vector<U> hashes(R);
        K rkey{};
        for(unsigned r=0;r<R;r++){
            unsigned p=r^(r>>1);if(r){int b=__builtin_ctz(r);rkey=q.add(rkey,p&(1u<<b)?neg[nl+b]:pos[nl+b]);}
            U h=q.hash(rkey);unsigned s=h&(2*R-1);hashes[p]=h;chain[p]=heads[s];heads[s]=p;
        }
        vector<vector<State>> pieces;
        for(int i=0;i<nb;i+=8){
            vector<State> s(1u<<min(8,nb-i));for(unsigned p=1;p<s.size();p++){
                int k=ids[i+__builtin_ctz(p)];s[p]=s[p&(p-1)];s[p].b+=packed[k];mpz_setbit(s[p].mask.get_mpz_t(),k);
            }pieces.push_back(move(s));
        }
        vector<State> next;
        auto flush=[&](){
            if(!next.empty()){descend(step+1,next);next.clear();mark();}
        };
        size_t ii=0;
        for(const auto& st:fr){
            if((ii++&63)==0)mark();K k{};
            if(st.b!=0){if(final)k[0]=mpz_fdiv_ui(st.b.get_mpz_t(),q.mod[0]);else k=q.enc(unpack(st.b));}
            for(unsigned l=0;l<L;l++){
                unsigned p=l^(l>>1);
                if(l){int b=__builtin_ctz(l);k=q.add(k,p&(1u<<b)?pos[b]:neg[b]);}
                U h=q.hash(k);
                for(int r=heads[h&(2*R-1)];r>=0;r=chain[r])if(hashes[r]==h){
                    U pat=(U(r)<<nl)|p;State s=st;
                    for(const auto& ch:pieces){const auto& y=ch[pat&255];s.b+=y.b;s.mask|=y.mask;pat>>=8;}
                    if(final){
                        if(s.b!=0)continue;
                        count[step+1]++;
                        if(s.mask!=0&&(!plant||s.mask==target)){hit=move(s.mask);return;}
                    }else{
                        // This also rejects hash collisions and any residue
                        // matches caused by truncation to machine-word factors.
                        if(s.b!=0){V y=unpack(s.b);red(y,H[t],0);if(y!=V{})continue;}
                        count[step+1]++;next.push_back(move(s));
                        if(next.size()==16384){flush();if(hit!=0)return;}
                    }
                }
                if((l&1048575)==1048575)mark();
            }
        }
        if(!final){flush();}
    }
    void run(){
        count[0]=1;descend(0,vector<State>{{-goal,0}});
        if(!plant&&hit==0&&count.back()!=1)throw runtime_error("wrong exact terminal count");
    }
};
int main(){
    static_assert(sizeof(U)==8);
    try{
        for(int n:{15,52,215}){Search s(n,true);s.run();if(!s.hit)throw runtime_error("planted miss");}
        cout<<"Three planted exact targets recovered"<<endl;
        for(int n=790;n<=2300;n++){
            Search s(n,false);s.run();
            if(s.hit!=0){cout<<"HIT "<<n<<" "<<s.hit.get_str(16)<<endl;break;}
            auto it=max_element(s.count.begin(),s.count.end());
            cout<<"OK "<<n<<" "<<s.count.size()-1<<" "<<*it<<" "<<s.stops[it-s.count.begin()]<<" "<<sec()<<endl;
        }
    }catch(const exception& e){cout<<"STOP "<<curN<<" "<<curA<<" -> "<<curT<<" batch "<<curSize<<" "<<e.what()<<" elapsed "<<sec()<<endl;}
}
'''
with TemporaryDirectory() as d:
    cc=Path(d)/"ep.cc";exe=Path(d)/"ep";cc.write_text(src)
    b=run(["g++","-O3","-std=c++17",str(cc),"-lgmpxx","-lgmp","-o",str(exe)],capture_output=True,text=True)
    if b.returncode:
        print(b.stderr[:3000])
    else:
        try:
            r=run([str(exe)],stdout=PIPE,stderr=PIPE,text=True,timeout=265)
            out=r.stdout
            if r.returncode: print("Exit",r.returncode,r.stderr[:1000])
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
            print("Complete",rows[0][0],"through",rows[-1][0],"joins per dimension summed",sum(r[1] for r in rows),
                  "greatest frontier (states,n,depth)",max((r[2],r[0],r[3]) for r in rows),
                  "first and last records",rows[0],rows[-1])
```
