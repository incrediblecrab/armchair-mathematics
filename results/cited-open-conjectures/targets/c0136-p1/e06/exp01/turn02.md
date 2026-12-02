```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run
from shutil import disk_usage
import os

work = Path(mkdtemp(prefix="dvv24-")).resolve()
print("checkpoint directory:", work, flush=True)
print("free disk bytes:", disk_usage(work).free, flush=True)
for path in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
    if Path(path).is_file():
        print("memory limit:", Path(path).read_text().strip(), flush=True)

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Z=mpz_class;
const int W=70,G=24;
int ct[W+2][W+3], deltaR[W+1][W+1][W+1];
unsigned long chooseM[69][69];
Z T[G+1],df[W+2],base[G+1],ratio[G+1][G+1];
Z mergeC[W+2][W+2], acc[W+1][G+1];
int genus;
struct Part { int n=0; int a[W+2]; }; // positive weights d_i-1, largest first
int rankP(const Part& p){
    int s=0,id=0;
    for(int i=0;i<p.n;++i){int v=p.a[i]; s+=v; id+=ct[s][v+1];}
    return id;
}
void insertP(Part& p,int v){
    int i=p.n++;
    while(i && p.a[i-1]<v){p.a[i]=p.a[i-1];--i;}
    p.a[i]=v;
}
template<class F> void enumerate(int s,int lo,Part& ascending,F& f){
    if(!s){
        Part p; p.n=ascending.n;
        reverse_copy(ascending.a,ascending.a+p.n,p.a);
        f(p);
        return;
    }
    for(int v=s;v>=lo;--v){
        if(s!=v && s-v<v) continue;
        ascending.a[ascending.n++]=v; enumerate(s-v,v,ascending,f); --ascending.n;
    }
}
struct Packed {
    vector<uint32_t> idx;
    vector<mp_limb_t> limbs;
    void init(int n){idx.resize(n); limbs.reserve(size_t(n)*5);}
    void put(int id,const Z& z){
        size_t n=mpz_size(z.get_mpz_t()),pos=limbs.size();
        if(n==0||n>=32||pos>=(1u<<27)) throw runtime_error("packing bounds");
        idx.at(id)=(uint32_t(pos)<<5)|uint32_t(n);
        auto p=mpz_limbs_read(z.get_mpz_t()); limbs.insert(limbs.end(),p,p+n);
    }
    mpz_srcptr read(int id,__mpz_struct& z) const {
        auto slot=idx.at(id);
        if(!(slot&31)) throw runtime_error("dependency not yet computed");
        return mpz_roinit_n(&z,limbs.data()+(slot>>5),slot&31);
    }
    Z get(int id)const{__mpz_struct z;return Z(read(id,z));}
    void save(ofstream& f)const{
        uint64_t n=idx.size(),m=limbs.size();
        f.write((char*)&n,8);f.write((char*)&m,8);
        f.write((char*)idx.data(),4*n);f.write((char*)limbs.data(),sizeof(mp_limb_t)*m);
    }
    void load(ifstream& f){
        uint64_t n=0,m=0;f.read((char*)&n,8);f.read((char*)&m,8);
        if(!f || n>4000000 || m>100000000)throw runtime_error("bad checkpoint");
        idx.resize(n);limbs.resize(m);
        f.read((char*)idx.data(),4*n);f.read((char*)limbs.data(),sizeof(mp_limb_t)*m);
        if(!f)throw runtime_error("short checkpoint");
    }
} Ftab[G+1], Atab[G+1]; // scaled ordinary integral, scaled integral with extra tau_0

void init(){
    static_assert(sizeof(unsigned long)>=8);
    for(int j=1;j<=W+2;++j)ct[0][j]=1;
    for(int j=W;j>=1;--j)for(int s=1;s<=W;++s)
        ct[s][j]=ct[s][j+1]+(s>=j?ct[s-j][j]:0);
    for(int v=1;v<=W;++v)for(int s=0;s<=W;++s)
        for(int k=1;s+k*v<=W;++k)
            deltaR[v][s][k]=deltaR[v][s][k-1]+ct[s+k*v][v+1];
    for(int m=0;m<=67;++m){
        chooseM[m][0]=chooseM[m][m]=1;
        for(int k=1;k<m;++k)chooseM[m][k]=chooseM[m-1][k-1]+chooseM[m-1][k];
    }
    df[0]=1;for(int d=1;d<=W+1;++d)df[d]=df[d-1]*(2*d+1);
    for(int d=2;d<=W;++d)for(int j=2;j+d-1<=W;++j)
        mergeC[d][j]=df[j+d-1]/df[j-1];
    Z b=1;
    for(int g=0;g<=G;++g){
        T[g]=1;
        for(int p=2;p<=2*g+1;++p){
            bool prime=true;for(int q=2;q*q<=p;++q)if(!(p%q))prime=false;
            if(prime)for(int k=p-1;k<=2*g;k*=p)
                for(int e=0;e<2*g/k;++e)T[g]*=p;
        }
        if(g)b*=24*g;
        base[g]=T[g]/b;
        for(int h=0;h<=g;++h)ratio[g][h]=T[g]/(T[h]*T[g-h]);
    }
}
Z value(int h,int zeros,int ones,const Part& p);
Z string_step(int h,int zeros,const Part& p){
    Z ans=0;
    for(int i=0,j;i<p.n;i=j){
        int v=p.a[i];for(j=i+1;j<p.n && p.a[j]==v;++j){}
        Part q=p;
        if(v==1)--q.n;else --q.a[j-1];
        ans+=(j-i)*value(h,zeros-1,v==1,q);
    }
    return ans;
}
Z value(int h,int zeros,int ones,const Part& p){
    if(h==1 && !p.n && !zeros && ones){
        Z v=1;for(int j=1;j<ones;++j)v*=j;return v; // T_2 <tau_1>_1 = 1
    }
    if(ones){
        Z v=value(h,zeros,0,p);
        for(int j=0;j<ones;++j)v*=2*h-2+p.n+zeros+j;
        return v;
    }
    if(zeros==2)return string_step(h,2,p);
    return (zeros?Atab[h]:Ftab[h]).get(rankP(p));
}
struct Group{int v,m,avail;};
struct Split{
    int d,ng=0;
    Group gr[W+1];
    int take[W+1];
    Z tmp,u,v;
    explicit Split(int deg,const Part& p):d(deg){
        for(int i=0,j;i<p.n;i=j){
            for(j=i+1;j<p.n&&p.a[i]==p.a[j];++j){}
            gr[ng++]={p.a[i],j-i,j-i-(i==0)};
        }
    }
    void side(Z& out,int h,int r,int rank,int n,bool left){
        if(!r){__mpz_struct z; mpz_set(out.get_mpz_t(),Atab[h].read(rank,z));return;}
        if(r==1){
            if(h==1 && !n){out=1;return;}
            __mpz_struct z;mpz_mul_ui(out.get_mpz_t(),Ftab[h].read(rank,z),2*h-2+n);return;
        }
        Part p;for(int i=0;i<ng;++i){
            int m=left?take[i]:gr[i].m-take[i];
            while(m--)p.a[p.n++]=gr[i].v;
        }
        insertP(p,r-1);
        __mpz_struct z;mpz_set(out.get_mpz_t(),Ftab[h].read(rankP(p),z));
    }
    void leaf(int wl,int il,int ir,int nl,int nr,unsigned long ways){
        int first=(3-(wl+2)%3)%3;
        for(int r=first;r<=d-2;r+=3){
            int s=d-2-r,h=(wl+2+r)/3,hh=genus-h;
            __mpz_struct zz,ww;
            mpz_srcptr x,y;
            if(!r)x=Atab[h].read(il,zz);else{side(u,h,r,il,nl,true);x=u.get_mpz_t();}
            if(!s)y=Atab[hh].read(ir,ww);else{side(v,hh,s,ir,nr,false);y=v.get_mpz_t();}
            if(ways!=1){mpz_mul_ui(tmp.get_mpz_t(),x,ways);x=tmp.get_mpz_t();}
            mpz_addmul(acc[r][h].get_mpz_t(),x,y);
        }
    }
    void visit(int i,int wl,int wr,int il,int ir,int nl,int nr,unsigned long ways){
        auto [b,m,avail]=gr[i];
        bool last=(i+1==ng);
        int start=0,step=1;
        if(last && d==2){
            if(b%3==0){if((wl+2)%3)return;}
            else{while((wl+b*start+2)%3)++start;step=3;}
        }
        for(int k=start;k<=avail;k+=step){
            take[i]=k;
            int l=wl+b*k,li=il+deltaR[b][wl][k],ri=ir+deltaR[b][wr][m-k];
            unsigned long mult=ways*chooseM[avail][k];
            if(last)leaf(l,li,ri,nl+k,nr+m-k,mult);
            else visit(i+1,l,wr+b*(m-k),li,ri,nl+k,nr+m-k,mult);
        }
    }
};
Z compute(const Part& p){
    int g=genus;
    if(p.n==1)return base[g];
    Part rest=p;
    int a=rest.a[--rest.n], d=a+1;
    Z ans=0;
    for(int i=0,j;i<rest.n;i=j){
        int b=rest.a[i];for(j=i+1;j<rest.n&&rest.a[j]==b;++j){}
        Part q=rest;q.a[i]+=a;
        for(int k=i;k && q.a[k]>q.a[k-1];--k)swap(q.a[k],q.a[k-1]);
        ans+=(j-i)*mergeC[d][b+1]*Ftab[g].get(rankP(q));
    }
    ans*=2;
    Z nonsep=0;
    for(int r=0;2*r<=d-2;++r){
        int s=d-2-r;
        Part q=rest;
        if(r>=2)insertP(q,r-1);
        if(s>=2)insertP(q,s-1);
        nonsep+=(r==s?1:2)*df[r]*df[s]*value(g-1,(r==0)+(s==0),(r==1)+(s==1),q);
    }
    ans+=(T[g]/T[g-1])*nonsep;
    for(int r=0;r<=d-2;++r)for(int h=1;h<g;++h)acc[r][h]=0;
    Split sp(d,rest);sp.visit(0,0,0,0,0,0,0,1);
    for(int r=0;r<=d-2;++r)for(int h=1;h<g;++h)if(acc[r][h]!=0)
        ans+=2*df[r]*df[d-2-r]*ratio[g][h]*acc[r][h];
    Z divisor=2*df[d];
    if(!mpz_divisible_p(ans.get_mpz_t(),divisor.get_mpz_t()))
        throw runtime_error("nonexact DVV division at genus "+to_string(g));
    mpz_divexact(ans.get_mpz_t(),ans.get_mpz_t(),divisor.get_mpz_t());
    return ans;
}
int main(int argc,char** argv){
    init(); int end=argc>1?atoi(argv[1]):G;
    for(int g=1;g<=end;++g){
        genus=g;string path="layer"+to_string(g)+".bin";
        ifstream fin(path,ios::binary);
        if(fin && g<G){Ftab[g].load(fin);Atab[g].load(fin);continue;}
        auto t=chrono::steady_clock::now();
        int w=3*g-3,n=ct[w][1],seen=0;
        Ftab[g].init(n);
        Z common=T[g],B=1;
        if(g==G)for(int p:{5,7,11,13,17,19,23,29,31,37,41,43,47})
            for(int j=0;j<48/(p-1);++j)B*=p;
        Part empty;
        if(g>=2){
            auto f=[&](const Part& p){
                if(rankP(p)!=seen)throw runtime_error("rank mismatch");
                Z x=compute(p);
                Ftab[g].put(seen++,x);
                // denom(x/T)=T/gcd(T,x). Thus the running LCM is T/common.
                mpz_gcd(common.get_mpz_t(),common.get_mpz_t(),x.get_mpz_t());
            };
            enumerate(w,1,empty,f);
            if(seen!=n)throw runtime_error("incomplete layer");
        }
        if(g<G){
            int cnt=0;Atab[g].init(ct[w+1][1]);
            auto f=[&](const Part& p){Atab[g].put(cnt++,string_step(g,1,p));};
            enumerate(w+1,1,empty,f);
            if(cnt!=ct[w+1][1])throw runtime_error("incomplete string layer");
            ofstream out(path+".part",ios::binary);Ftab[g].save(out);Atab[g].save(out);out.close();
            if(!out||rename((path+".part").c_str(),path.c_str()))throw runtime_error("checkpoint write");
        }
        Z den=T[g]/common;
        cout<<"g="<<g<<" partitions="<<seen<<" D="<<den<<" seconds="
            <<chrono::duration<double>(chrono::steady_clock::now()-t).count()<<endl;
        if(g==G){
            Z L=1;int hist5[20]={},hist7[20]={},bad=0;int id=0;
            auto f=[&](const Part& p){
                Z x=Ftab[g].get(id++),a;
                mpz_gcd(a.get_mpz_t(),T[g].get_mpz_t(),x.get_mpz_t());
                Z deni=T[g]/a;
                mpz_remove(deni.get_mpz_t(),deni.get_mpz_t(),Z(2).get_mpz_t());
                mpz_remove(deni.get_mpz_t(),deni.get_mpz_t(),Z(3).get_mpz_t());
                Z tmp;
                ++hist5[mpz_remove(tmp.get_mpz_t(),deni.get_mpz_t(),Z(5).get_mpz_t())];
                ++hist7[mpz_remove(tmp.get_mpz_t(),deni.get_mpz_t(),Z(7).get_mpz_t())];
                if(!mpz_divisible_p(B.get_mpz_t(),deni.get_mpz_t())){
                    if(!bad){cout<<"EXCESS degrees:";for(int i=0;i<p.n;++i)cout<<" "<<p.a[i]+1;
                        cout<<" integral="<<x/a<<"/"<<T[g]/a<<endl;}++bad;
                }
                mpz_lcm(L.get_mpz_t(),L.get_mpz_t(),deni.get_mpz_t());
            };enumerate(w,1,empty,f);
            cout<<"L="<<L<<" B="<<B<<" excess tuples="<<bad<<endl;
            cout<<"hist5:";for(int x:hist5)cout<<" "<<x;cout<<endl;
            cout<<"hist7:";for(int x:hist7)cout<<" "<<x;cout<<endl;
        }
    }
}
'''
(work/"scan.cpp").write_text(src)
cmd = ["c++","-std=c++17","-O3","-DNDEBUG","scan.cpp","-lgmpxx","-lgmp","-o","scan"]
r = run(cmd,cwd=work,capture_output=True,text=True)
if r.returncode:
    print(r.stderr[:4000])
else:
    # Calibrate the exact recurrence and checkpoint lower layers before the large scan.
    r = run(["./scan","20"],cwd=work,timeout=265)
    print("return code:",r.returncode,flush=True)
```
