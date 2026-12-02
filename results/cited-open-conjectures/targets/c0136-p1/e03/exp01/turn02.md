```python
import os, shutil, subprocess, tempfile, time
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="dvv22-"))
print("work directory:", wd, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
using V=vector<int>;
using U=unsigned long;
static_assert(sizeof(U)>=8);
int ge[67][65], sh[65][65][65], vp[2][66], vf[2][23];
U C[65][65];
Z odd[66],denbase[23];
vector<Z> A[23], H[23]; // pure positive-weight partitions; same with an extra tau_0
int hist[2][128], seen;
const int primes[]={7,5};
auto start=chrono::steady_clock::now();

int rankp(const V &t,int begin=0){
    int w=0,k=0;
    for(int i=int(t.size())-1;i>=begin;--i){
        w+=t[i]-1; k+=ge[t[i]][w];
    }
    return k;
}
const Z& get(const vector<Z>&v,int i){
    assert(i>=0 && size_t(i)<v.size());
    return v[i];
}
void add(Z& z,const Z& a,U b){mpz_addmul_ui(z.get_mpz_t(),a.get_mpz_t(),b);}
Z eval(int g,V t);
Z stringsum(int g,const V& rest){
    Z z=0;
    for(int i=0,j;i<int(rest.size());i=j){
        int a=rest[i];
        for(j=i+1;j<int(rest.size()) && rest[j]==a;++j){}
        if(!a)continue;
        V b=rest; --b[i];
        add(z,eval(g,move(b)),U(j-i)*(2*a+1));
    }
    return z;
}
Z eval(int g,V t){ // t sorted, genus supplied by its caller
    assert(g>=1 && !t.empty());
    auto one=lower_bound(t.begin(),t.end(),1);
    if(one!=t.end() && *one==1){
        if(t.size()==1){assert(g==1);return 3;}
        U f=3*(2*g-3+t.size()); t.erase(one);
        Z z=eval(g,move(t)); z*=f; return z;
    }
    if(t.front()!=0)return get(A[g],rankp(t));
    if(t.size()>=2 && t[1]==0){
        t.erase(t.begin());return stringsum(g,t);
    }
    return get(H[g],rankp(t,1));
}

struct Group{int v,c;};
struct Split{
    int g,r,s,w,h;
    array<Group,16> b;
    Z by[23],tmp;
    const Z& component(int d,int wt,int n,int k,int genus,U& scale){
        if(d==0)return get(H[genus],k);
        if(d==1){
            if(!n){assert(genus==1);return odd[1];}
            scale*=3*(2*genus-2+n);
        }else k+=ge[d][wt+d-1]; // inserted weight d-1 is smaller than every old part
        return get(A[genus],k);
    }
    void visit(int i,int wl,int wr,int nl,int nr,int kl,int kr,U m){
        if(r==s && 2*wl>w)return;
        int v=b[i].v,c=b[i].c;
        int hi=c,lo=0,step=1;
        if(r==s)hi=min(hi,(w/2-wl)/v);
        if(i==h-1){
            int residue=(wl+r+2)%3;
            if(v%3==0){if(residue)return;}
            else{lo=((3-residue)*(v%3))%3;step=3;}
        }
        for(int a=lo;a<=hi;a+=step){
            int bcount=c-a, l=wl+v*a, rr=wr+v*bcount;
            int k=kl+sh[v][wl][a], kk=kr+sh[v][wr][bcount];
            U mm=m*C[c][a];
            if(i+1<h){visit(i+1,l,rr,nl+a,nr+bcount,k,kk,mm);continue;}
            int gl=(l+r+2)/3,gr=g-gl;
            assert(gl>=1 && gr>=1 && 3*gr==rr+s+2);
            if(r!=s || l!=rr)mm*=2;
            const Z& x=component(r,l,nl+a,k,gl,mm);
            const Z& y=component(s,rr,nr+bcount,kk,gr,mm);
            mpz_mul(tmp.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
            add(by[gl],tmp,mm);
        }
    }
    Z run(){
        visit(0,0,0,0,0,0,0,1);
        Z z=0;
        for(int i=1;i<g;++i)add(z,by[i],C[g][i]);
        assert(mpz_even_p(z.get_mpz_t())); z>>=1;return z;
    }
};

Z dvv(int g,const V& t){
    if(t.size()==1)return odd[t[0]];
    int d=t[0]; V rest(t.begin()+1,t.end());
    Z z=0;
    array<Group,16> groups; int h=0;
    for(int j=int(rest.size()),i;j>0;j=i){
        int v=rest[j-1]; for(i=j-1;i>0 && rest[i-1]==v;--i){}
        groups[h++]={v-1,j-i};
        V a=rest; a.erase(a.begin()+i);
        a.insert(lower_bound(a.begin(),a.end(),v+d-1),v+d-1);
        add(z,get(A[g],rankp(a)),U(j-i)*(2*v+1));
    }
    for(int r=0;2*r<=d-2;++r){
        int s=d-2-r;
        V a=rest;
        a.insert(a.begin(),s);a.insert(a.begin(),r);
        add(z,eval(g-1,move(a)),U(r==s?1:2)*12*g);
        Split sp;sp.g=g;sp.r=r;sp.s=s;sp.w=3*g-3-(d-1);sp.h=h;
        copy_n(groups.begin(),h,sp.b.begin());
        z+=sp.run();
    }
    return z;
}

void cert(int g,const V& t,const Z& z){
    Z den=denbase[g]; for(int d:t)den*=odd[d];
    mpq_class f(z,den); f.canonicalize();
    cout<<"tuple";for(int d:t)cout<<" "<<d;cout<<" = "<<f<<endl;
}
void countval(int g,const V& t,const Z& z){
    for(int j=0;j<2;++j){
        int n=vf[j][g]; for(int d:t)n+=vp[j][d];
        Z q,p=primes[j];
        int e=max(0,n-int(mpz_remove(q.get_mpz_t(),z.get_mpz_t(),p.get_mpz_t())));
        assert(e<128);hist[j][e]++;
        if(g==22 && e>(j==0?7:11)){
            cout<<"EXCESS p="<<primes[j]<<" e="<<e<<endl;cert(g,t,z);exit(0);
        }
    }
}
template<class F> void parts(int w,int minv,V& t,F& f){
    if(!w){f(t);return;}
    t.push_back(w+1);f(t);t.pop_back();
    for(int x=w/2;x>=minv;--x){
        t.push_back(x+1);parts(w-x,x,t,f);t.pop_back();
    }
}

int main(int argc,char**argv){
    int endg=argc>1?atoi(argv[1]):22;
    for(int i=0;i<65;++i){
        C[i][0]=C[i][i]=1;
        for(int j=1;j<i;++j)C[i][j]=C[i-1][j-1]+C[i-1][j];
    }
    for(int i=0;i<67;++i)ge[i][0]=1;
    for(int v=64;v>=1;--v)for(int w=1;w<=64;++w)
        ge[v][w]=ge[v+1][w]+(w>=v?ge[v][w-v]:0);
    for(int v=1;v<=63;++v)for(int w=0;w<=63;++w)
        for(int a=1;w+v*a<=63;++a)sh[v][w][a]=sh[v][w][a-1]+ge[v+1][w+v*a];
    odd[0]=1;
    for(int d=1;d<=65;++d)odd[d]=odd[d-1]*(2*d+1);
    denbase[0]=1;for(int g=1;g<=22;++g)denbase[g]=denbase[g-1]*(24*g);
    for(int j=0;j<2;++j){
        Z p=primes[j],q;
        for(int d=0;d<=65;++d)vp[j][d]=mpz_remove(q.get_mpz_t(),odd[d].get_mpz_t(),p.get_mpz_t());
        for(int g=0;g<=22;++g)vf[j][g]=mpz_remove(q.get_mpz_t(),denbase[g].get_mpz_t(),p.get_mpz_t());
    }
    V t;
    for(int g=1;g<=endg;++g){
        int w=3*g-3;
        if(g>=2){
            A[g].resize(ge[1][w]);seen=0;
            for(auto& row:hist)fill(row,row+128,0);
            auto calc=[&](const V& a){
                int k=seen++;assert(k==rankp(a));
                A[g][k]=dvv(g,a);
                if(g>=21)countval(g,a,A[g][k]);
                if(g==2 && a.size()==3){
                    Z den=denbase[g]*odd[2]*odd[2]*odd[2];
                    assert(240*A[g][k]==7*den);
                }
            };
            parts(w,1,t,calc);assert(seen==ge[1][w]);
            if(g>=21){
                for(int j=0;j<2;++j){
                    cout<<"g="<<g<<" p="<<primes[j]<<" histogram:";
                    int hi=127;while(hi && !hist[j][hi])--hi;
                    for(int e=0;e<=hi;++e)cout<<" "<<hist[j][e];
                    cout<<" total="<<seen<<endl;
                }
            }
        }
        if(g<endg){
            H[g].resize(ge[1][w+1]);int k=0;
            auto zero=[&](const V& a){H[g][k++]=stringsum(g,a);};
            parts(w+1,1,t,zero);assert(k==ge[1][w+1]);
            if(g>=2){
                int keep=ge[2][w]+ge[2][w-1]+ge[2][w-2];
                A[g].resize(keep);A[g].shrink_to_fit();
            }
        }
        if(g>=16)cout<<"finished g="<<g<<" elapsed="
             <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''
try:
    (wd/"dvv.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    build = subprocess.run([cc,"-O3","-std=c++17",str(wd/"dvv.cpp"),"-lgmpxx","-lgmp","-o",str(wd/"run")],
                           capture_output=True,text=True,timeout=35)
    if build.returncode:
        print(build.stderr[:5000], flush=True)
    else:
        p = subprocess.run([str(wd/"run"),"22"],timeout=253)
        print("returncode",p.returncode,flush=True)
except subprocess.TimeoutExpired:
    print("time slice expired; source and executable retained at",wd,flush=True)
```

