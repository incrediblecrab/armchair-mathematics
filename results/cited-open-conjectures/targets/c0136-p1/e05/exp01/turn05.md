```python
from pathlib import Path
import subprocess
import tempfile

src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
static_assert(sizeof(U)==8);
constexpr int L=69, G=23;
int P[L][L], inc[L][L][L], dv[2][L], sv[2];
U C[L][L];
Z df[L], scale[G+1];
vector<Z> core[G+1], zero1[G+1];
const int primes[]={5,7};
auto started=chrono::steady_clock::now();
double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-started).count();}

void init(){
    for(int j=0;j<L;j++)P[0][j]=1;
    for(int j=1;j<L;j++)for(int w=1;w<L;w++)
        P[w][j]=P[w][j-1]+(w>=j?P[w-j][j]:0);
    for(int b=1;b<L;b++)for(int w=0;w<L;w++)
        for(int k=1;w+b*k<L;k++)inc[b][k][w]=inc[b][k-1][w]+P[w+b*k][b-1];
    // There are at most 65 remaining marks in any separating term.
    for(int n=0;n<=66;n++){
        C[n][0]=C[n][n]=1;
        for(int j=1;j<n;j++)C[n][j]=C[n-1][j-1]+C[n-1][j];
    }
    df[0]=1;for(int d=1;d<L;d++)df[d]=df[d-1]*(2*d+1);
    scale[0]=1;for(int g=1;g<=G;g++)scale[g]=scale[g-1]*(24*g);
    for(int i=0;i<2;i++){
        Z tmp,p=primes[i];
        sv[i]=mpz_remove(tmp.get_mpz_t(),scale[G].get_mpz_t(),p.get_mpz_t());
        for(int d=0;d<L;d++)
            dv[i][d]=mpz_remove(tmp.get_mpz_t(),df[d].get_mpz_t(),p.get_mpz_t());
    }
}
int rank_(const vector<int>& t,int first){
    int w=0,R=0;
    for(int i=first;i<(int)t.size();i++){int b=t[i]-1;w+=b;R+=P[w][b-1];}
    return R;
}
// All stored values are N = 24^g g! I product_i (2d_i+1)!!.
void val(Z& out,int g,vector<int> t,bool buildingZero=false){
    int n=t.size();assert(g>=1 && n);
    if(n==1){assert(t[0]==3*g-2);out=df[t[0]];return;}
    sort(t.begin(),t.end());
    int z=lower_bound(t.begin(),t.end(),1)-t.begin();
    int o=upper_bound(t.begin(),t.end(),1)-t.begin()-z;
    if(o){
        t.erase(t.begin()+z,t.begin()+z+o);
        if(t.empty()){assert(g==1);out=3;for(int k=1;k<n;k++)out*=3*k;}
        else{val(out,g,t);for(int k=n-o;k<n;k++)out*=3*(2*g-2+k);}
    }else if(!z)out=core[g][rank_(t,0)];
    else if(z==1 && !buildingZero)out=zero1[g][rank_(t,1)];
    else{
        t.erase(t.begin());out=0;Z child;
        for(int i=z-1;i<(int)t.size();){
            int d=t[i],j=i+1;while(j<(int)t.size() && t[j]==d)j++;
            t[i]--;val(child,g,t);t[i]++;
            mpz_addmul_ui(out.get_mpz_t(),child.get_mpz_t(),(j-i)*(2*d+1));i=j;
        }
    }
    assert(out>0);
}
struct Group{int b,m;};
struct Split{
    const vector<Group>& gs; int g,r,s,tag,n;Z& out;Z tmp;
    void term(int w,int A,int B,int nl,U ways){
        int num=w+(r>=2?3:r+2);
        assert(num%3==0);
        int h=num/3,k=g-h;
        assert(h>=1 && k>=1);
        const Z *x,*y;U c=C[g][h];
        if(r==0)x=&zero1[h][A];
        else if(r==1 && !nl){assert(h==1);x=&df[1];}
        else{x=&core[h][A];if(r==1)c*=3*(2*h-2+nl);}
        if(s==0)y=&zero1[k][B];
        else if(s==1 && nl==n){assert(k==1);y=&df[1];}
        else{y=&core[k][B];if(s==1)c*=3*(2*k-2+n-nl);}
        mpz_mul(tmp.get_mpz_t(),x->get_mpz_t(),y->get_mpz_t());
        if((__uint128_t)c*ways>(U)-1)tmp*=ways;else c*=ways;
        mpz_addmul_ui(out.get_mpz_t(),tmp.get_mpz_t(),c);
    }
    void rec(int i,int w,int v,int A,int B,int nl,U ways){
        int b=gs[i].b,m=gs[i].m,lo=(i==tag);
        auto mult=C[m-lo];
        if(i+1==(int)gs.size()){
            int u=w+(r>=2?3:r+2),step=1;
            if(b%3==0){if(u%3)return;}
            else{while((u+b*lo)%3)lo++;step=3;}
            for(int a=lo;a<=m;a+=step)
                term(w+b*a,A+inc[b][a][w],B+inc[b][m-a][v],nl+a,
                     ways*mult[a-(i==tag)]);
        }else for(int a=lo;a<=m;a++)
            rec(i+1,w+b*a,v+b*(m-a),A+inc[b][a][w],B+inc[b][m-a][v],
                nl+a,ways*mult[a-lo]);
    }
};
void compute(Z& out,int g,const vector<int>& t){
    int n=t.size(),d=t.front();
    if(n==1){out=df[d];return;}
    vector<int> rest(t.begin()+1,t.end());
    vector<Group> gs;
    for(int b:rest){
        if(gs.empty() || gs.back().b!=b-1)gs.push_back({b-1,1});
        else gs.back().m++;
    }
    Z child;out=0;
    for(int j=0;j<(int)rest.size();){
        int b=rest[j],k=j+1;while(k<(int)rest.size() && rest[k]==b)k++;
        rest[j]=b+d-1;val(child,g,rest);rest[j]=b;
        mpz_addmul_ui(out.get_mpz_t(),child.get_mpz_t(),(k-j)*(2*b+1));j=k;
    }
    int tag=0;for(int i=1;i<(int)gs.size();i++)if(gs[i].m<=gs[tag].m)tag=i;
    for(int r=0;r<=d-2;r++){
        int s=d-2-r;
        if(r<=s){
            rest.push_back(r);rest.push_back(s);val(child,g-1,rest);
            rest.pop_back();rest.pop_back();
            mpz_addmul_ui(out.get_mpz_t(),child.get_mpz_t(),(r==s?12:24)*g);
        }
        // Orient the ordered split by a fixed labelled mark, absorbing 1/2.
        Split sp{gs,g,r,s,tag,n-1,out,{}};
        sp.rec(0,max(0,r-1),max(0,s-1),
               r>=2?P[r-1][r-2]:0,s>=2?P[s-1][s-2]:0,0,1);
    }
}
template<class F> void parts(int w,int lim,vector<int>& t,F& f){
    if(!w){f(t);return;}
    for(int b=min(w,lim);b>=1;b--){t.push_back(b+1);parts(w-b,b,t,f);t.pop_back();}
}
void table(int g,bool z){
    int w=3*g-3+(int)z,count=P[w][w];
    auto& arr=z?zero1[g]:core[g];
    arr.resize(count);
    int i=count;vector<int> desc;
    auto visit=[&](const vector<int>& v){
        vector<int> t(v.rbegin(),v.rend());--i;
        if(i%4096==0)assert(rank_(t,0)==i);
        if(z){t.insert(t.begin(),0);val(arr[i],g,t,true);}
        else compute(arr[i],g,t);
    };
    parts(w,w,desc,visit);assert(i==0);
}
mpq_class reduced(vector<int> t){
    sort(t.begin(),t.end());Z den=scale[G];
    for(int d:t)den*=df[d];
    mpq_class x(core[G][rank_(t,0)],den);x.canonicalize();return x;
}
int main(){
    init();assert(P[66][66]==2323520);
    for(int g=1;g<=G;g++){
        if(g>=2)table(g,false);
        if(g<G)table(g,true);
        if(g==2){
            vector<int> t={2,2,2};
            assert(core[2][rank_(t,0)]*240==7*scale[2]*df[2]*df[2]*df[2]);
        }
        if(g>=16)cout<<"completed genus "<<g<<" at "<<elapsed()<<" s"<<endl;
    }
    array<array<int,64>,2> hist{};
    array<vector<int>,2> best;
    int maxe[2]={-1,-1},idx=P[66][66];
    Z u,ps[2]={5,7};vector<int> desc;
    auto visit=[&](const vector<int>& t){
        const Z& num=core[G][--idx];assert(num>0);
        for(int i=0;i<2;i++){
            int v=sv[i];for(int d:t)v+=dv[i][d];
            int a=mpz_remove(u.get_mpz_t(),num.get_mpz_t(),ps[i].get_mpz_t());
            int e=max(0,v-a);assert(e<64);
            hist[i][e]++;if(e>maxe[i]){best[i]=t;maxe[i]=e;}
        }
    };
    parts(66,66,desc,visit);assert(!idx);
    for(int i=0;i<2;i++){
        int total=0;cout<<"p="<<primes[i]<<" counts:";
        for(int e=0;e<=maxe[i];e++){cout<<" "<<hist[i][e];total+=hist[i][e];}
        assert(total==2323520);cout<<"\nmaximizer:";
        for(int d:best[i])cout<<" "<<d;
        cout<<"\nfraction: "<<reduced(best[i])<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="dvv23-") as directory:
    work = Path(directory)
    (work / "scan.cc").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", "scan.cc", "-lgmpxx", "-lgmp",
                    "-o", "scan"], cwd=work, check=True)
    subprocess.run(["./scan"], cwd=work, check=True)
```
