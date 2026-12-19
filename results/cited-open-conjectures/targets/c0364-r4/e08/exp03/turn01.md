```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,9>;
using T=array<A,8>;
A r{},g{},mu{},mn{},mx{},alpha{8,8,8},gl{},gh{};
T plant{};
vector<T> pref[6561], witnesses;
long long profiles=0, contents=0, baseCalls=0, plantCalls=0, joint[4]={}, nc=0;
int best=1000000;
int key(const A&p){return ((p[0]*9+p[1])*9+p[2])*9+p[3];}
bool columns(const A&u,const A&v,int gap){
    int a=gap,b=0;
    for(int j=0;j<8;j++){b+=v[j]; if(b>a)return false; a+=u[j];}
    return true;
}
void makepref(int i,A p,T&t){
    if(i==4){
        pref[key(p)].push_back(t);
        for(int j=0;j<8;j++){mn[j]=min(mn[j],p[j]);mx[j]=max(mx[j],p[j]);}
        return;
    }
    for(int a=0;a<=i;a++)for(int b=a;b<=i;b++){
        A h{};h[a]++;h[b]++;
        if(i && !columns(t[i-1],h,1))continue;
        bool ok=true;
        for(int j=1;j<=i;j++)if(p[j]+h[j]>p[j-1])ok=false;
        if(!ok)continue;
        A q=p; for(int j=0;j<=i;j++)q[j]+=h[j];
        t[i]=h;makepref(i+1,q,t);
    }
}
void printA(const A&a,int n){
    cout<<"[";for(int j=0;j<n;j++){if(j)cout<<",";cout<<a[j];}cout<<"]";
}
void printT(const T&t){
    cout<<"[";
    for(int i=0;i<8;i++){if(i)cout<<",";cout<<"[";
        bool first=true;
        for(int j=0;j<8;j++)for(int k=0;k<t[i][j];k++){
            if(!first)cout<<",";cout<<j+1;first=false;
        }
        cout<<"]";
    }cout<<"]";
}
struct Search{
    bool planted,save;
    int M,limit,n=0,cap[8][8]{},totalcap[8][8]{},dom[8][5]{};
    T w{};
    Search(bool z,int lim,bool keep):planted(z),save(keep),M(z?3:1),limit(lim){
        if(z)plantCalls++;else baseCalls++;
        for(int j=0;j<8;j++){
            cap[3][j]=z?(j<2?0:6):2;
            if(z)totalcap[3][j]=8*min(3,j+1);
            else for(int k=0;k<=j;k++)totalcap[3][j]+=mx[k];
        }
        for(int i=4;i<8;i++){
            for(int j=0;j<8;j++){
                cap[i][j]=min(M*r[i],M*g[i-1]+(j?cap[i-1][j-1]:0));
                totalcap[i][j]=totalcap[i-1][j]+cap[i][j];
            }
            A sortR{};for(int k=4;k<=i;k++)sortR[k-4]=M*r[k];
            sort(sortR.begin(),sortR.begin()+i-3,greater<int>());
            for(int k=1;k<=i-3;k++)dom[i][k]=dom[i][k-1]+sortR[k-1];
        }
    }
    void go(int i,const A&p){
        if(i==3){
            if(planted){
                if(p!=alpha || !columns(plant[3],w[4],3*g[3]))return;
                n++;
                if(save){for(int k=0;k<4;k++)w[k]=plant[k];witnesses.push_back(w);}
            }else{
                for(const auto&t:pref[key(p)])if(columns(t[3],w[4],g[3])){
                    n++;
                    if(save){for(int k=0;k<4;k++)w[k]=t[k];witnesses.push_back(w);}
                    if(n==limit)break;
                }
            }
            return;
        }
        int cum=0;
        for(int j=0;j<8;j++){cum+=p[j];if(cum>totalcap[i][j])return;}
        if(planted){
            for(int s=1;s<i-3;s++){
                int supply=0;
                for(int j=0;j<8;j++)
                    supply+=max(0,p[j]-max(alpha[j],j+s<8?p[j+s]:0));
                if(supply<dom[i][s])return;
            }
        }
        int lo[8],hi[8],slo[9]{},shi[9]{},need[8],t=i-4;
        int b=i==7?0:-M*g[i];
        for(int j=0;j<8;j++){
            if(i<7)b+=w[i+1][j]; need[j]=b;
            lo[j]=j<t?0:max(0,p[j]-(planted?alpha[j-t]:mx[j-t]));
            hi[j]=min(p[j]-p[j+1],p[j]-(planted?alpha[j]:mn[j]));
            if(hi[j]<lo[j])return;
        }
        for(int j=7;j>=0;j--){slo[j]=slo[j+1]+lo[j];shi[j]=shi[j+1]+hi[j];}
        int len=M*r[i];if(len<slo[0] || len>shi[0])return;
        A q=p;
        auto fill=[&](auto&&self,int j,int left)->void{
            if(j==8){go(i-1,q);return;}
            int used=len-left;
            if(used<need[j])return;
            int a=max(lo[j],left-shi[j+1]),b=min({hi[j],left-slo[j+1],cap[i][j]-used});
            for(int h=a;h<=b && n<limit;h++){
                q[j]=p[j]-h;w[i][j]=h;self(self,j+1,left-h);
            }
        };
        fill(fill,0,len);
    }
    int run(){
        A p=mu;for(int&x:p)x*=M;go(7,p);return n;
    }
};
bool noncol(const vector<T>&v){
    int u=0,vv=0;
    for(int i=0;i<8&&!u;i++)for(int j=0;j<8&&!u;j++){
        u=v[1][i][j]-v[0][i][j];vv=v[2][i][j]-v[0][i][j];
    }
    for(int i=0;i<8;i++)for(int j=0;j<8;j++)
        if(u*(v[2][i][j]-v[0][i][j])!=vv*(v[1][i][j]-v[0][i][j]))return true;
    return false;
}
int mult[7]{},nv;
vector<signed char> bc,pc;
int gid(const A&h){int id=0;for(int j=3;j<7;j++)id+=(h[j]-gl[j])*mult[j];return id;}
int countAt(const A&h,bool z){
    auto &c=(z?pc:bc)[gid(h)];
    if(c<0){g=h;c=Search(z,z?1:4,false).run();}
    return c;
}
void box(A l,A h){
    int b=countAt(l,false);if(b==4 || !countAt(h,true))return;
    int k=3;for(int j=4;j<7;j++)if(h[j]-l[j]>h[k]-l[k])k=j;
    if(h[k]==l[k]){
        joint[b]++;
        if(b==3){
            g=l; witnesses.clear();Search(false,4,true).run();
            if(noncol(witnesses)){
                nc++;
                cout<<"HIT r=";printA(r,8);cout<<" g=";printA(g,7);cout<<" mu=";printA(mu,8);
                cout<<" base=";for(const T&t:witnesses)printT(t);
                witnesses.clear();Search(true,1,true).run();cout<<" planted=";printT(witnesses[0]);cout<<endl;
            }
        }
        return;
    }
    int mid=(h[k]+l[k])/2;
    A a=h;a[k]=mid;box(l,a);
    a=l;a[k]=mid+1;box(a,h);
}
void weights(int j,int left,int upper,int idx){
    if(j==7){
        if(left)return;
        contents++;
        fill(bc.begin(),bc.end(),-1);fill(pc.begin(),pc.end(),-1);
        box(gl,gh);
        if(idx==0){
            for(int id=0;id<nv;id++){
                A h=gl;
                for(int k=3;k<7;k++)h[k]+=id/mult[k]%(gh[k]-gl[k]+1);
                if(!countAt(h,true))continue;
                g=h;int b=Search(false,best,false).run();
                if(b<best){
                    best=b;cout<<"small-tail planted control: base="<<b<<" r=";printA(r,8);
                    cout<<" g=";printA(g,7);cout<<" mu=";printA(mu,8);cout<<endl;
                }
            }
        }
        return;
    }
    int low=j<3?3:0,high=min({left,upper,j>=4?2:100});
    for(int x=low;x<=high;x++){
        if(left-x>(6-j)*x)continue;
        mu[j]=x;weights(j+1,left-x,x,idx);
    }
}
int main(int argc,char**argv){
    int start=argc>1?atoi(argv[1]):0, end=argc>2?atoi(argv[2]):1296;
    int seconds=argc>3?atoi(argv[3]):225;
    auto tic=chrono::steady_clock::now();
    mn.fill(100);T t{};makepref(0,A{},t);
    plant[0][0]=6;plant[1][0]=2;plant[1][1]=4;
    plant[2][1]=4;plant[2][2]=2;plant[3][2]=6;
    for(int i=0;i<4;i++)r[i]=2;
    for(int j=0;j<3;j++)gl[j]=gh[j]=1;
    int stop=start;
    for(int idx=start;idx<end;idx++){
        int z=idx,sum=8;
        for(int j=7;j>=4;j--){r[j]=1+z%6;z/=6;sum+=r[j];}
        nv=1;
        for(int j=3;j<7;j++){
            gl[j]=max(0,r[j+1]-r[j]);gh[j]=r[j+1];
            mult[j]=nv;nv*=gh[j]-gl[j]+1;
        }
        profiles+=nv;bc.resize(nv);pc.resize(nv);
        weights(0,sum,sum,idx);stop=idx+1;
        if(nc || chrono::duration<double>(chrono::steady_clock::now()-tic).count()>seconds)break;
        if(stop%216==0)cout<<"checkpoint "<<stop<<" profiles="<<profiles<<" contents="<<contents<<endl;
    }
    cout<<"range=["<<start<<","<<stop<<") profiles="<<profiles<<" contents="<<contents
        <<" base_calls="<<baseCalls<<" planted_calls="<<plantCalls<<" joint_by_base=";
    for(auto x:joint)cout<<x<<" ";cout<<"noncollinear_hits="<<nc<<endl;
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if compiler:
    work = Path(tempfile.mkdtemp(prefix="lr-prefix-"))
    exe = work / "search"
    built = subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                           input=src, text=True, capture_output=True)
    if built.returncode:
        print(built.stderr)
    else:
        print("executable", exe, flush=True)
        subprocess.run([str(exe), "0", "1296", "225"], timeout=270)
else:
    print("No C++ compiler; use the Python tableau recursion next.")
```
