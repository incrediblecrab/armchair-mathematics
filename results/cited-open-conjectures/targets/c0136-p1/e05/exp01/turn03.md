```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="dvv23-", dir=".")).resolve()
print("workspace", work, flush=True)
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Z=mpz_class;
using U=unsigned long;
static_assert(sizeof(U)==8);
constexpr int L=69;
int P[L][L], inc[L][L][L];
U choose_[L][L];
Z df[72], scale[24];
vector<Z> core[24], zero_[24];
int goal;
auto start_=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start_).count();}

void init(){
    for(int j=0;j<L;j++)P[0][j]=1;
    for(int j=1;j<L;j++)for(int w=1;w<L;w++)
        P[w][j]=P[w][j-1]+(w>=j?P[w-j][j]:0);
    for(int b=1;b<L;b++)for(int w=0;w<L;w++)
        for(int k=1;w+b*k<L;k++)inc[b][k][w]=inc[b][k-1][w]+P[w+b*k][b-1];
    for(int n=0;n<L;n++){
        choose_[n][0]=choose_[n][n]=1;
        for(int j=1;j<n;j++)
            choose_[n][j]=choose_[n-1][j-1]+choose_[n-1][j];
    }
    df[0]=1;for(int d=1;d<72;d++)df[d]=df[d-1]*(2*d+1);
    scale[0]=1;for(int g=1;g<=23;g++)scale[g]=scale[g-1]*(24*g);
}
int rank_(const vector<int>& t,int first){
    int w=0,R=0;
    for(int i=first;i<(int)t.size();i++){int b=t[i]-1;w+=b;R+=P[w][b-1];}
    return R;
}
// t consists of actual descendant degrees. The only extra states needed for
// nonseparating terms have at most two zeros, eliminated by string/dilaton.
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
    else if(z==1 && !buildingZero)out=zero_[g][rank_(t,1)];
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
    void rec(int i,int w,int v,int A,int B,int nl,U ways){
        if(i==(int)gs.size()){
            // w,v include the seeds r-1,s-1 only for actual core marks.
            int num=w+(r>=2?3:r+2);
            if(num%3)return;
            int h=num/3,k=g-h;
            assert(h>=1 && k>=1);
            const Z *x,*y;U c=choose_[g][h];
            if(r==0)x=&zero_[h][A];
            else if(r==1 && !nl){assert(h==1);x=&df[1];}
            else{x=&core[h][A];if(r==1)c*=3*(2*h-2+nl);}
            if(s==0)y=&zero_[k][B];
            else if(s==1 && nl==n){assert(k==1);y=&df[1];}
            else{y=&core[k][B];if(s==1)c*=3*(2*k-2+n-nl);}
            mpz_mul(tmp.get_mpz_t(),x->get_mpz_t(),y->get_mpz_t());
            if((__uint128_t)c*ways>(U)-1)tmp*=ways;else c*=ways;
            mpz_addmul_ui(out.get_mpz_t(),tmp.get_mpz_t(),c);
            return;
        }
        int b=gs[i].b,m=gs[i].m,lo=(i==tag),step=1;
        if(i+1==(int)gs.size()){
            int u=w+(r>=2?3:r+2);
            if(b%3==0){if(u%3)return;}
            else{while((u+b*lo)%3)lo++;step=3;}
        }
        for(int a=lo;a<=m;a+=step){
            U mult=i==tag?choose_[m-1][a-1]:choose_[m][a];
            rec(i+1,w+b*a,v+b*(m-a),A+inc[b][a][w],B+inc[b][m-a][v],
                nl+a,ways*mult);
        }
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
        // A specified labelled mark lies on the left: this absorbs the 1/2
        // exactly, including for r=s and identical parts of the partition.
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
    auto& arr=z?zero_[g]:core[g];
    arr.resize(count);
    string name=(z?"z":"c")+to_string(g)+".raw";
    FILE* fp=fopen(name.c_str(),"rb");
    if(fp){for(auto& x:arr)assert(mpz_inp_raw(x.get_mpz_t(),fp)>0);
        assert(fgetc(fp)==EOF);fclose(fp);return;}
    int i=count;vector<int> desc;
    auto visit=[&](const vector<int>& v){
        vector<int> t(v.rbegin(),v.rend());--i;
        if(i%4096==0)assert(rank_(t,0)==i);
        if(z){t.insert(t.begin(),0);val(arr[i],g,t,true);}
        else compute(arr[i],g,t);
    };
    parts(w,w,desc,visit);assert(i==0);
    string tmp=name+".partial";fp=fopen(tmp.c_str(),"wb");assert(fp);
    for(auto& x:arr)assert(mpz_out_raw(fp,x.get_mpz_t())>0);
    assert(!fclose(fp));assert(!rename(tmp.c_str(),name.c_str()));
}
int main(int argc,char** argv){
    goal=atoi(argv[1]);assert(goal>=2 && goal<=23);init();
    for(int g=1;g<=goal;g++){
        if(g>=2)table(g,false);
        if(g<goal)table(g,true);
        cerr<<g<<" "<<secs()<<" sec\n";
    }
    for(int p:{5,7}){
        vector<int> hist(32);int maxe=-1;vector<int> best,desc;
        int w=3*goal-3,idx=P[w][w];Z den,num,u;
        auto visit=[&](const vector<int>& t){
            num=core[goal][--idx];den=scale[goal];for(int d:t)den*=df[d];
            auto vden=mpz_remove(u.get_mpz_t(),den.get_mpz_t(),Z(p).get_mpz_t());
            auto vnum=mpz_remove(u.get_mpz_t(),num.get_mpz_t(),Z(p).get_mpz_t());
            int e=max(0,(int)vden-(int)vnum);assert(e<(int)hist.size());
            hist[e]++;if(e>maxe){best=t;maxe=e;}
        };
        parts(w,w,desc,visit);assert(!idx);
        cout<<p<<" hist";for(int j=0;j<=maxe;j++)cout<<" "<<hist[j];
        cout<<" witness";for(int d:best)cout<<" "<<d;cout<<endl;
    }
}
'''
(work/"scan.cc").write_text(src)
cmd = ["g++","-std=c++17","-O3","scan.cc","-lgmpxx","-lgmp","-o","scan"]
subprocess.run(cmd,cwd=work,check=True)
r=subprocess.run(["./scan","15"],cwd=work,capture_output=True,text=True,timeout=240)
print("status",r.returncode,r.stderr,r.stdout,flush=True)
```
