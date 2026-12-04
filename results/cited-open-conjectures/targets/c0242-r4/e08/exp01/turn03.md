```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
from math import comb
from time import monotonic

cpp = r'''
#include <gmpxx.h>
#include <array>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <iostream>
#include <cmath>
#include <chrono>
#include <stdexcept>
using namespace std;
using Z=mpz_class;
using V=array<Z,4>;
using U=unsigned long;
using Key=array<U,4>;
using Clock=chrono::steady_clock;
Clock::time_point deadline;
void checktime(){if(Clock::now()>deadline) throw runtime_error("time");}
struct Basis{array<V,4> r{}; int d=0;};
void axpy(Z& a,const Z& b,const Z& c){mpz_addmul(a.get_mpz_t(),b.get_mpz_t(),c.get_mpz_t());}
void submul(Z& a,const Z& b,const Z& c){mpz_submul(a.get_mpz_t(),b.get_mpz_t(),c.get_mpz_t());}
void reduce1(V& x,const V& h,int i){
    if(x[i]>=0 && x[i]<h[i])return;
    Z q,r;
    mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x[i].get_mpz_t(),h[i].get_mpz_t());
    x[i]=move(r);
    for(int j=i+1;j<4;j++)submul(x[j],q,h[j]);
}
void reduce(V& x,const Basis& B,int i){for(;i<B.d;i++)reduce1(x,B.r[i],i);}
void insert(Basis& B,V x){
    bool changed=false;
    for(int i=0;i<B.d;i++){
        V& h=B.r[i];
        reduce1(x,h,i);
        if(x[i]==0)continue;
        Z g,u,v;
        mpz_gcdext(g.get_mpz_t(),u.get_mpz_t(),v.get_mpz_t(),h[i].get_mpz_t(),x[i].get_mpz_t());
        Z a=h[i]/g,b=x[i]/g;
        V row{};
        for(int j=i;j<4;j++){
            row[j]=u*h[j]+v*x[j];
            x[j]=a*x[j]-b*h[j];
        }
        reduce(row,B,i+1);reduce(x,B,i+1);h=move(row);changed=true;
    }
    if(x!=V{}){
        if(B.d>=4||x[B.d]==0)throw runtime_error("unexpected pivot");
        if(x[B.d]<0)for(auto& v:x)v=-v;
        B.r[B.d++]=move(x);changed=true;
    }
    if(changed)for(int i=B.d-2;i>=0;i--)reduce(B.r[i],B,i+1);
}
double logdet(const Basis& B){
    if(B.d<4)return -1e20;
    double s=0;for(int i=0;i<4;i++){long e;double m=mpz_get_d_2exp(&e,B.r[i][i].get_mpz_t());s+=e+log2(m);}return s;
}
struct Hash{
    size_t operator()(const Key& k)const{
        U h=0;
        for(U x:k){x+=0x9e3779b97f4a7c15UL+h;x=(x^(x>>30))*0xbf58476d1ce4e5b9UL;x=(x^(x>>27))*0x94d049bb133111ebUL;h=x^(x>>31);}
        return h;
    }
};
struct Quot{
    V g{};array<V,4> u{};Key mod{};int d=0;bool truncated=false;
    void init(const Basis& H,const Basis& K,int n){
        for(int j=0;j<4;j++){
            array<mpq_class,4> c{};Z den=1;
            for(int i=j;i>=0;i--){
                c[i]=int(i==j);
                for(int l=i+1;l<=j;l++)c[i]-=K.r[i][l]*c[l];
                c[i]/=K.r[i][i];
                mpz_lcm(den.get_mpz_t(),den.get_mpz_t(),c[i].get_den_mpz_t());
            }
            V v{}; for(int i=0;i<=j;i++)v[i]=(den/c[i].get_den())*c[i].get_num();
            Z gg=den;
            for(int i=0;i<=j;i++){
                Z x=0;for(int l=i;l<=j;l++)axpy(x,H.r[i][l],v[l]);
                mpz_gcd(gg.get_mpz_t(),gg.get_mpz_t(),x.get_mpz_t());
            }
            Z m=den/gg;if(m==1)continue;
            U limit=(1UL<<60)-1, mm=1;
            if(m<=limit)mm=m.get_ui();
            else{
                truncated=true;
                for(U p=2;p<=U(n+4)&&p<=limit/mm;p++)
                    while(p<=limit/mm && mpz_divisible_ui_p(m.get_mpz_t(),p)){
                        mm*=p;mpz_divexact_ui(m.get_mpz_t(),m.get_mpz_t(),p);
                    }
            }
            if(mm>1){u[d]=move(v);g[d]=move(gg);mod[d++]=mm;}
        }
    }
    Key encode(const V& x)const{
        Key k{};
        for(int i=0;i<d;i++){
            Z z=0;for(int j=0;j<4;j++)if(u[i][j]!=0)axpy(z,u[i][j],x[j]);
            mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),g[i].get_mpz_t());
            k[i]=mpz_fdiv_ui(z.get_mpz_t(),mod[i]);
        }
        return k;
    }
    Key add(Key x,const Key& y)const{
        for(int i=0;i<d;i++){x[i]+=y[i];if(x[i]>=mod[i])x[i]-=mod[i];}return x;
    }
    Key neg(Key x)const{for(int i=0;i<d;i++)if(x[i])x[i]=mod[i]-x[i];return x;}
};
struct State{Z b,mask;};
struct Result{size_t peak=1;int joins=0;Z mask=0;bool found=false;};
struct Chunk{int start,count;vector<Z> sums;};
int current_n,current_a,current_t;
size_t current_front;
Result search(int n,bool planted){
    int depth=n/2+1;
    unsigned shift=n+3*(32-__builtin_clz(unsigned(n)))+4;
    Z base=Z(1)<<shift;
    auto unpack=[&](Z x){
        V out{};
        for(int j=0;j<4;j++){
            mpz_fdiv_r_2exp(out[j].get_mpz_t(),x.get_mpz_t(),shift);
            if(mpz_tstbit(out[j].get_mpz_t(),shift-1))out[j]-=base;
            x-=out[j];x>>=shift;
        }
        if(x!=0)throw runtime_error("packing overflow");
        return out;
    };
    vector<V> v(n+1);vector<Z> packed(n+1);
    Z c=1;
    for(int k=0;k<=n;k++){
        v[k][0]=(k&1)?-c:c;
        for(int j=1;j<4;j++)v[k][j]=v[k][j-1]*k;
        Z b=v[k][3];for(int j=2;j>=0;j--){b<<=shift;b+=v[k][j];}
        packed[k]=move(b);c=c*(n-k)/(k+1);
    }
    vector<Basis> H(depth+1);vector<double> ld(depth+1);
    vector<int> order,off(depth+1);
    for(int a=0;a<depth;a++){
        off[a]=order.size();if(a)order.push_back(a);if(a!=n-a)order.push_back(n-a);
    }
    off[depth]=order.size();
    for(int a=depth-1;a>=0;a--){
        H[a]=H[a+1];insert(H[a],v[a]);if(a!=n-a)insert(H[a],v[n-a]);ld[a]=logdet(H[a]);
    }
    Z goal=0,goalMask=0;
    if(planted)for(int k=1;k<=n;k++)if((k*k+3*k+7)%13<5){goal+=packed[k];mpz_setbit(goalMask.get_mpz_t(),k);}
    Result res;
    vector<State> front{{-goal,0}};
    for(int a=0,t;a<depth;a=t){
        current_n=n;current_a=a;current_front=front.size();checktime();
        if(n+1-2*a<=15)t=depth;
        else{
            double best=-1e90;int far=a;bool any=false;t=a+1;
            for(int h=a+1;h<=min(a+16,depth-1)&&H[h].d==4;h++){
                far=h;
                double gain=round((ld[h]-ld[a])*1e6)/1e6;
                int bits=off[h]-off[a];
                double score=gain-bits;
                if(score>=best){best=score;t=h;}
                if(gain>0.5)any=true;
                if(gain>=bits+3)break;
            }
            if(far==a)t=depth;else if(!any)t=far;
        }
        current_t=t;
        bool final=t==depth;int count=off[t]-off[a];
        Quot Q;
        if(!final)Q.init(H[a],H[t],n);
        else{Q.d=1;Q.mod[0]=(1UL<<61)-1;}
        vector<Key> cs(count);
        for(int i=0;i<count;i++){
            int k=order[off[a]+i];
            if(final)cs[i][0]=mpz_fdiv_ui(packed[k].get_mpz_t(),Q.mod[0]);
            else cs[i]=Q.encode(v[k]);
        }
        int fb=0;for(size_t f=front.size()-1;f;f>>=1)fb++;
        int nr=min({count,17,(count+fb+1)/2}),nl=count-nr;
        if(nl>19||count>36)throw runtime_error("block too large");
        vector<Key> R(1u<<nr),L(1u<<nl);
        for(unsigned i=1;i<R.size();i++){unsigned bit=__builtin_ctz(i);R[i]=Q.add(R[i&(i-1)],Q.neg(cs[nl+bit]));}
        for(unsigned i=1;i<L.size();i++)L[i]=Q.add(L[i&(i-1)],cs[__builtin_ctz(i)]);
        unordered_map<Key,int,Hash> dict;
        dict.reserve(R.size());vector<int> link(R.size(),-1);
        for(unsigned i=0;i<R.size();i++){
            auto z=dict.emplace(R[i],int(i));
            if(!z.second){link[i]=z.first->second;z.first->second=i;}
        }
        vector<Chunk> chunks;
        for(int b=0;b<count;b+=8){
            int nb=min(8,count-b);
            Chunk ch{b,nb,vector<Z>(1u<<nb)};
            for(unsigned m=1;m<ch.sums.size();m++)
                ch.sums[m]=ch.sums[m&(m-1)]+packed[order[off[a]+b+__builtin_ctz(m)]];
            chunks.push_back(move(ch));
        }
        vector<State> next;
        size_t it=0;
        for(const auto& st:front){
            if(((it++)&63)==0)checktime();
            Key key{};
            if(st.b!=0){
                if(final)key[0]=mpz_fdiv_ui(st.b.get_mpz_t(),Q.mod[0]);
                else key=Q.encode(unpack(st.b));
            }
            for(unsigned l=0;l<L.size();l++){
                auto match=dict.find(Q.add(key,L[l]));
                if(match==dict.end())continue;
                for(int r=match->second;r>=0;r=link[r]){
                    U pat=(U(r)<<nl)|l;
                    Z b=st.b;
                    for(const auto& ch:chunks)b+=ch.sums[(pat>>ch.start)&((1u<<ch.count)-1)];
                    if(final&&b!=0)continue;
                    if(!final&&Q.truncated){V w=unpack(b);reduce(w,H[t],0);if(w!=V{})continue;}
                    Z mask=st.mask;
                    for(U p=pat;p;p&=p-1)mpz_setbit(mask.get_mpz_t(),order[off[a]+__builtin_ctzl(p)]);
                    if(final&&mask!=0&&(!planted||mask==goalMask)){res.mask=mask;res.found=true;return res;}
                    if(next.size()>=220000)throw runtime_error("frontier cap");
                    next.push_back({move(b),move(mask)});
                }
            }
        }
        if(next.empty())throw runtime_error("lost known feasible profile");
        res.peak=max(res.peak,next.size());res.joins++;
        front.swap(next);
    }
    return res;
}
int main(){
    static_assert(sizeof(U)>=8);
    deadline=Clock::now()+chrono::seconds(252);
    try{
        for(int n:{14,23,52,109,215,449,731}){
            Result r=search(n,true);if(!r.found)throw runtime_error("planted miss");
            cout<<"Planted exact target recovered at "<<n<<endl;
        }
        size_t p=0;int pn=0;long joins=0;
        for(int n=731;n<=4096;n++){
            Result r=search(n,false);
            if(r.found){cout<<"HIT "<<n<<" "<<r.mask.get_str(16)<<endl;return 0;}
            if(r.peak>p){p=r.peak;pn=n;}joins+=r.joins;
            if(n%32==0||n==731||r.peak>=30000)cout<<"Complete "<<n<<" joins "<<joins<<" peak "<<p<<" at "<<pn<<endl;
        }
    }catch(const exception& e){cout<<"STOP n "<<current_n<<" depth "<<current_a<<" next "<<current_t<<" previous states "<<current_front<<" : "<<e.what()<<endl;}
}
'''
with TemporaryDirectory() as d:
    src=Path(d)/"scan.cc"; exe=Path(d)/"scan"
    src.write_text(cpp)
    build=run(["g++","-std=c++17","-O3",str(src),"-lgmpxx","-lgmp","-o",str(exe)],stdout=PIPE,stderr=PIPE,text=True)
    if build.returncode:
        print(build.stderr[:4000])
    else:
        ans=run([str(exe)],text=True,stdout=PIPE,stderr=PIPE,timeout=265)
        print(ans.stdout, end="")
        if ans.returncode:
            print("Executable failed:",ans.returncode,ans.stderr[:1000])
        for line in ans.stdout.splitlines():
            if line.startswith("HIT "):
                _,n,h=line.split(); n=int(n); h=int(h,16)
                S=[k for k in range(n+1) if h>>k&1]
                M=tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
                print("Independent centered certificate:",n,S,M)
                assert S and 0 not in S and M==(0,0,0,0)
```
